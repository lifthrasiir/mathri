/-
The table-maker's dilemma of the binary32 `atanh`, from the output side: what the regions of
`Mathri.Asinh.F32.CR.AtanhCert` say about `RN(artanh y ± 16·2^-53·artanh y)`.

* `margin_lane_tanh`: if `F = artanh y` lies within `b` of a midpoint `μ`, `y = tanh F` lies within
  the margin `K·2^-60·tanh μ` of the lane `tanh μ`.
* `good_lanes_atanh`: so `y` is `GoodA` unless it is listed.
* `atanh_small_normal`, `atanh_small_sub`: `0 ≤ y ≤ 2^-13`, where `artanh y ± b` round to `y`.
-/
module

public import Mathri.F32.TanhReal
public import Mathri.Asinh.F32.CR.AtanhTMDCell
public import Mathri.Asinh.F32.CR.AtanhCert
import Mathri.Asinh.F32.CR.TMDNear
import Mathri.Real.Tanh
import Mathri.Log.F32.CR.TMDMid

@[expose] public section

namespace Mathri.Asinh.F32.CR

open Mathri.F32 Mathri.LaneGeo FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Sinh.F32.CR (hyp_taylor)

/-! ## The regions -/

/-- The constants of a region enclose `e^(2h·2^i)`, `e^(2h·2^L)` and `e^(2·z0)`, with
`z0 = (2^24 + 1)·2^(k-37)` and `h = 2^(k-36)`. -/
private theorem constEncA {R : RegionT} {listed : ℕ → Bool} {Km k : ℕ} (h : AtanhCert.AtanhOK R listed Km k) :
    ConstEncT 96 R.cs R.e0 R.r ((2 ^ 24 + 1) * 2 ^ k / 2 ^ 37) (2 ^ k / 2 ^ 36) := by
  have := constEncT_of h.cs h.r h.e0
  rwa [show (((2 ^ 24 + 1) * 2 ^ (k + 12) : ℕ) : ℝ) / 2 ^ 48 / 2 = (2 ^ 24 + 1) * 2 ^ k / 2 ^ 37 by
    push_cast; rw [pow_add]; field_simp; norm_num] at this

/-! ## The margin of a lane -/

/-- `|tanh a - tanh b| ≤ |a - b|·(1 + 2^-40)` for `|a - b| ≤ 2^-41`. -/
private theorem tanh_sub_le {a b : ℝ} (hd : |a - b| ≤ 1 / 2 ^ 41) :
    |Real.tanh a - Real.tanh b| ≤ |a - b| * (1 + 1 / 2 ^ 40) := by
  have hca := Real.cosh_pos a
  have hcb := Real.cosh_pos b
  have e : Real.tanh a - Real.tanh b = Real.sinh (a - b) / (Real.cosh a * Real.cosh b) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_sub]
    field_simp
  have h1 : 1 ≤ Real.cosh a * Real.cosh b := by
    have := Real.one_le_cosh a; have := Real.one_le_cosh b; nlinarith
  have hd1 : |a - b| ≤ 1 := hd.trans (by norm_num)
  obtain ⟨t1, -⟩ := hyp_taylor hd1
  have hs : |Real.sinh (a - b)| ≤ |a - b| + |a - b| ^ 3 / 4 := by
    have := abs_sub_abs_le_abs_sub (Real.sinh (a - b)) (a - b)
    linarith only [this, t1]
  have hd0 := abs_nonneg (a - b)
  have hd3 : |a - b| ^ 3 / 4 ≤ |a - b| * (1 / 2 ^ 40) := by
    have h2 : |a - b| ^ 2 ≤ 1 / 2 ^ 82 := by
      calc |a - b| ^ 2 ≤ (1 / 2 ^ 41) ^ 2 := pow_le_pow_left₀ hd0 hd 2
        _ = _ := by norm_num
    have : |a - b| ^ 3 = |a - b| * |a - b| ^ 2 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left h2 hd0
    linarith only [this, hd0]
  rw [e, abs_div, abs_of_pos (mul_pos hca hcb)]
  calc |Real.sinh (a - b)| / (Real.cosh a * Real.cosh b) ≤ |Real.sinh (a - b)| :=
        div_le_self (abs_nonneg _) h1
    _ ≤ _ := by linarith only [hs, hd3]

/-- `μ ≤ (1 + μ)·tanh μ`, from `μ·cosh μ ≤ (1 + μ)·sinh μ`. -/
private theorem le_mul_tanh (μ : ℝ) : μ ≤ (1 + μ) * Real.tanh μ := by
  have hc := Real.cosh_pos μ
  have := mul_cosh_le μ
  rw [Real.tanh_eq_sinh_div_cosh, ← mul_div_assoc, le_div_iff₀ hc]
  exact this

/-- **The margin of a lane**: if `F` lies within `16·2^-53·F` of `μ < 2^(k-12)`, then
`|tanh F - tanh μ| ≤ Km·2^-60·tanh μ` when `Km` meets the bound of the generator. -/
private theorem margin_lane_tanh {μ F : ℝ} {k Km : ℕ}
    (hK : 2 ^ 11 * (2 ^ 12 + 2 ^ k) * (2 ^ 20 + 1) ≤ Km * 2 ^ 32)
    (hk : k ≤ 16) (hμ0 : 0 < μ) (hμk : μ < 2 ^ k / 2 ^ 12)
    (hd : |F - μ| ≤ 16 / 2 ^ 53 * F) :
    |Real.tanh F - Real.tanh μ| ≤ (Km : ℝ) / 2 ^ 60 * Real.tanh μ := by
  have hP : (2 : ℝ) ^ k / 2 ^ 12 ≤ 16 := by
    rw [div_le_iff₀ (by norm_num)]
    calc (2 : ℝ) ^ k ≤ 2 ^ 16 := pow_le_pow_right₀ (by norm_num) hk
      _ = _ := by norm_num
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  have hFμ : F ≤ μ * (1 + 1 / 2 ^ 48) := by nlinarith only [d2, hμ0]
  have hdb : |F - μ| ≤ 16 / 2 ^ 53 * (1 + 1 / 2 ^ 48) * μ := by
    calc _ ≤ 16 / 2 ^ 53 * F := hd
      _ ≤ 16 / 2 ^ 53 * (μ * (1 + 1 / 2 ^ 48)) := by gcongr
      _ = _ := by ring
  have hd41 : |F - μ| ≤ 1 / 2 ^ 41 := by
    calc _ ≤ 16 / 2 ^ 53 * (1 + 1 / 2 ^ 48) * μ := hdb
      _ ≤ 16 / 2 ^ 53 * (1 + 1 / 2 ^ 48) * 16 := by gcongr; linarith only [hμk, hP]
      _ ≤ _ := by norm_num
  have hm := tanh_sub_le hd41
  have hm' : |Real.tanh F - Real.tanh μ| ≤ 1 / 2 ^ 49 * (1 + 1 / 2 ^ 39) * μ := by
    calc _ ≤ |F - μ| * (1 + 1 / 2 ^ 40) := hm
      _ ≤ 16 / 2 ^ 53 * (1 + 1 / 2 ^ 48) * μ * (1 + 1 / 2 ^ 40) := by gcongr
      _ ≤ _ := by nlinarith only [hμ0]
  have hK' : (2 : ℝ) ^ 11 * (2 ^ 12 + 2 ^ k) * (2 ^ 20 + 1) ≤ Km * 2 ^ 32 := by exact_mod_cast hK
  set P : ℝ := 2 ^ k / 2 ^ 12
  have hP0 : 0 < P := by positivity
  have hkP : (2 : ℝ) ^ k = 2 ^ 12 * P := by simp only [P]; field_simp
  rw [hkP] at hK'
  have hT0 : 0 < Real.tanh μ := tanh_pos_of_pos hμ0
  have h1 := le_mul_tanh μ
  have h2 : (1 + μ) * Real.tanh μ ≤ (1 + P) * Real.tanh μ :=
    mul_le_mul_of_nonneg_right (by linarith only [hμk]) hT0.le
  have h3 : 1 / 2 ^ 49 * (1 + 1 / 2 ^ 39) * (1 + P) ≤ (Km : ℝ) / 2 ^ 60 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith only [hK', hP0]
  calc _ ≤ 1 / 2 ^ 49 * (1 + 1 / 2 ^ 39) * μ := hm'
    _ ≤ 1 / 2 ^ 49 * (1 + 1 / 2 ^ 39) * ((1 + P) * Real.tanh μ) :=
        mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (by positivity)
    _ = 1 / 2 ^ 49 * (1 + 1 / 2 ^ 39) * (1 + P) * Real.tanh μ := by ring
    _ ≤ _ := by gcongr

/-! ## The lanes -/

/-- The lanes of the regions `k < 16` and of the last. -/
private theorem atanh_lanes (k : ℕ) (hk : k ≤ 16) :
    (AtanhCert.atanh k).nb * 2 ^ (AtanhCert.atanh k).cs.length = (if k < 16 then 2 ^ 23 else
      (AtanhCert.atanh 16).nb * 2 ^ (AtanhCert.atanh 16).cs.length) := by
  rw [(AtanhCert.atanh_spec k hk).2]
  split_ifs with h
  · interval_cases k <;> rfl
  · obtain rfl : k = 16 := by omega
    rw [(AtanhCert.atanh_spec 16 le_rfl).2]

set_option maxRecDepth 4000 in
/-- **Every input with `2^-13 ≤ artanh y < 8.6644` whose word is not listed**: `artanh y ± b` round
alike. -/
theorem good_lanes_atanh {y : ℝ} (hg : OnGrid y) (hy1 : y < 1) (hF1 : 1 / 2 ^ 13 ≤ Real.artanh y)
    (hF2 : Real.artanh y < 86644 / 10000)
    (hlast : ∀ i : ℕ, ((2 ^ 24 + 2 * i + 1 : ℕ) : ℝ) / 2 ^ 21 < 86645 / 10000 →
      i < (AtanhCert.atanh 16).nb * 2 ^ (AtanhCert.atanh 16).cs.length)
    (hnl : ∀ N E dd : ℕ, y = N * 2 ^ ulpE ((E : ℤ) - 151 + dd) → N < 2 ^ 24 →
      (E + dd < 25 ∨ 2 ^ 23 ≤ N) → AtanhCells.listed (nearWord E dd N) = false) :
    GoodA y := by
  set F := Real.artanh y with hFdef
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF1
  have hy0 : 0 < y := by
    by_contra h; push Not at h
    have := Real.artanh_nonpos h; linarith only [this, hF0]
  have hGF : Real.tanh F = y := Real.tanh_artanh ⟨by linarith only [hy0], hy1⟩
  unfold GoodA; rw [← hFdef, abs_of_pos hF0]
  set b := 16 / 2 ^ 53 * F with hb
  have hb0 : 0 ≤ b := by positivity
  by_contra hne
  set KB := Int.log 2 F
  have hK1 : (2 : ℝ) ^ KB ≤ F := Int.zpow_log_le_self (by norm_num) hF0
  have hK2 : F < (2 : ℝ) ^ (KB + 1) := Int.lt_zpow_succ_log_self (by norm_num) F
  have hKlo : (-13 : ℤ) ≤ KB := by
    by_contra h
    have : (2 : ℝ) ^ (KB + 1) ≤ 2 ^ (-13 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e : (2 : ℝ) ^ (-13 : ℤ) = 1 / 2 ^ 13 := by norm_num
    rw [e] at this
    linarith only [this, hK2, hF1]
  have hKhi : KB ≤ 3 := by
    by_contra h
    have : (2 : ℝ) ^ (4 : ℤ) ≤ 2 ^ KB := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith only [this, hK1, hF2]
  have hb30 : b ≤ F / 2 ^ 30 := by rw [hb]; linarith only [hF0]
  obtain ⟨i, hi, hμ⟩ := Mathri.Log.F32.CR.mid_of_ne (by omega) hK1 hK2 hb0 hb30 hne
  obtain ⟨k, hk⟩ : ∃ k : ℕ, KB = k - 13 := ⟨(KB + 13).toNat, by omega⟩
  have hk16 : k ≤ 16 := by omega
  have hz : (2 : ℝ) ^ (KB - 24) = 2 ^ k / 2 ^ 37 := by
    rw [hk, show (k : ℤ) - 13 - 24 = k - 37 by ring, zpow_sub₀ (by norm_num), zpow_natCast]; norm_num
  set μ : ℝ := ((2 ^ 24 + 2 * i + 1 : ℕ) : ℝ) * 2 ^ k / 2 ^ 37 with hμdef
  have hμe : (2 ^ 24 + 2 * (i : ℝ) + 1) * 2 ^ (KB - 24) = μ := by
    rw [hz, hμdef]; push_cast; ring
  rw [hμe] at hμ
  have hμ0 : 0 < μ := by positivity
  have hμk : μ < 2 ^ k / 2 ^ 12 := by
    have : ((2 ^ 24 + 2 * i + 1 : ℕ) : ℝ) < 2 ^ 25 := by
      have : 2 ^ 24 + 2 * i + 1 < 2 ^ 25 := by omega
      exact_mod_cast this
    rw [hμdef, div_lt_div_iff₀ (by norm_num) (by norm_num)]
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    nlinarith only [this, h2k]
  obtain ⟨hok, hnb⟩ := AtanhCert.atanh_spec k hk16
  have hKm : 2 ^ 11 * (2 ^ 12 + 2 ^ k) * (2 ^ 20 + 1) ≤ AtanhCert.atanhK k * 2 ^ 32 := by
    interval_cases k <;> decide
  have hmar := margin_lane_tanh hKm hk16 hμ0 hμk (by rw [← hb]; exact hμ)
  rw [hGF] at hmar
  -- the lane is in the region
  have hJ : i < (AtanhCert.atanh k).nb * 2 ^ (AtanhCert.atanh k).cs.length := by
    rw [atanh_lanes k hk16]
    split_ifs with h16
    · exact hi
    · obtain rfl : k = 16 := by omega
      apply hlast
      have hμ' := (abs_le.1 hμ).1
      have : μ = ((2 ^ 24 + 2 * i + 1 : ℕ) : ℝ) / 2 ^ 21 := by rw [hμdef]; norm_num; ring
      rw [← this]
      have : b ≤ 86644 / 10000 / 2 ^ 30 := by rw [hb]; linarith only [hF2, hF0]
      linarith only [hμ', hF2, this]
  -- `y = n·2^e`
  obtain ⟨m, e, hy, hm, he⟩ := hg
  have hm0 : 0 < m := by
    by_contra h
    have : (m : ℝ) * 2 ^ e ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast not_lt.1 h) (zpow_pos (by norm_num) _).le
    linarith only [this, hy, hy0]
  have hn : y = ((m.toNat : ℕ) : ℝ) * 2 ^ e := by
    rw [hy, ← Int.cast_natCast, Int.toNat_of_nonneg hm0.le]
  have hn24 : m.toNat < 2 ^ 24 := by have := (abs_lt.1 hm).2; omega
  have hc := constEncA hok
  rw [show (96 : ℕ) = (AtanhCert.atanh k).C.P by rw [hok.P]] at hc
  have hμz : μ = (2 ^ 24 + 1) * 2 ^ k / 2 ^ 37 + i * (2 ^ k / 2 ^ 36) := by
    rw [hμdef]; push_cast; ring
  rw [hμz] at hmar
  have hmk : (AtanhCert.atanhK k : ℝ) / 2 ^ 60 * Real.tanh ((2 ^ 24 + 1) * 2 ^ k / 2 ^ 37 + i * (2 ^ k / 2 ^ 36)) ≤
      ((AtanhCert.atanh k).C.K : ℝ) / 2 ^ (AtanhCert.atanh k).C.M *
        Real.tanh ((2 ^ 24 + 1) * 2 ^ k / 2 ^ 37 + i * (2 ^ k / 2 ^ 36)) := by rw [hok.K, hok.M]
  have hmx : (AtanhCert.atanhK k : ℝ) / 2 ^ 60 * Real.tanh ((2 ^ 24 + 1) * 2 ^ k / 2 ^ 37 + i * (2 ^ k / 2 ^ 36)) ≤
      ((AtanhCert.atanh k).Kx : ℝ) / 2 ^ (AtanhCert.atanh k).Mx *
        Real.tanh ((2 ^ 24 + 1) * 2 ^ k / 2 ^ 37 + i * (2 ^ k / 2 ^ 36)) := by rw [hok.Kx, hok.Mx]
  rw [hn] at hmar
  by_cases hJh : i ∈ (AtanhCert.atanh k).hard
  · obtain ⟨dd, N, hnear, hl⟩ := hok.near i hJh
    obtain ⟨hv', hN2, hN1⟩ := RegionT.near hok.ok hok.parts hc hnear hmk he hn24 hmar
    rw [hnl N (AtanhCert.atanh k).C.E dd (hn.trans hv') hN2 hN1] at hl
    exact absurd hl (by decide)
  · exact RegionT.far hok.ok hok.pt hok.parts hc hJ hJh hmk hmx he hn24 hmar

/-! ## Small inputs -/

/-- `|artanh y - y| ≤ y³` for `0 ≤ y ≤ 2^-13`. -/
private theorem artanh_near {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2 ^ 13) : |Real.artanh y - y| ≤ y ^ 3 := by
  set F := Real.artanh y
  have hF0 : 0 ≤ F := Real.artanh_nonneg h0
  have hy1 : y < 1 := by linarith only [h1]
  -- `F ≤ 1/8`, as `y ≤ tanh(1/8)`
  have ht8 := Mathri.Sinh.tanh_tiny_nonneg (a := 1 / 8) (by norm_num) le_rfl
  have hF8 : F ≤ 1 / 8 := by
    have : y ≤ Real.tanh (1 / 8) := by
      have := (abs_le.1 ht8).1; norm_num at this ⊢; linarith only [this, h1]
    calc F ≤ Real.artanh (Real.tanh (1 / 8)) :=
          Real.artanh_le_artanh (by linarith only [h0]) (Real.tanh_lt_one _) this
      _ = 1 / 8 := Real.artanh_tanh _
  have hGF : Real.tanh F = y := Real.tanh_artanh ⟨by linarith only [h0], hy1⟩
  have ht := Mathri.Sinh.tanh_tiny_nonneg hF0 hF8
  rw [hGF] at ht
  rw [abs_sub_comm]
  obtain ⟨a1, a2⟩ := abs_le.1 ht
  have hF2 : F ^ 2 ≤ 1 / 64 := by nlinarith only [hF0, hF8]
  have hF3 : F ^ 3 ≤ F / 64 := by
    have : F ^ 3 = F * F ^ 2 := by ring
    rw [this]; nlinarith only [hF2, hF0]
  -- `F ≤ y·128/127`
  have hFy : F ≤ y * (128 / 127) := by linarith only [a1, hF3]
  have hF3y : F ^ 3 ≤ (y * (128 / 127)) ^ 3 := pow_le_pow_left₀ hF0 hFy 3
  have e : (y * (128 / 127)) ^ 3 = y ^ 3 * (128 / 127) ^ 3 := by ring
  have hy3 : 0 ≤ y ^ 3 := by positivity
  rw [abs_le]; constructor <;> nlinarith only [a1, a2, hF3y, e, hy3]

/-- A normal binary32 `v = M·s ≤ 2^-13`, `2^23 ≤ M < 2^24`: `artanh v ± b` round to `v`. -/
theorem atanh_small_normal {M : ℕ} (hM1 : 2 ^ 23 ≤ M) (hM2 : M < 2 ^ 24)
    {KB : ℤ} (hKB : -126 ≤ KB) (hv : (M : ℝ) * 2 ^ ulpE KB ≤ 1 / 2 ^ 13) :
    GoodA (M * 2 ^ ulpE KB) := by
  set s : ℝ := 2 ^ ulpE KB with hs
  have hs0 : 0 < s := two_zpow_pos' _
  have hU : ulpE KB = KB - 23 := by unfold ulpE; omega
  have hKs : (2 : ℝ) ^ KB = 2 ^ 23 * s := by
    rw [hs, hU, zpow_sub₀ (by norm_num)]; field_simp
  have hK1 : (2 : ℝ) ^ (KB + 1) = 2 ^ 24 * s := by
    rw [zpow_add_one₀ (by norm_num), hKs]; ring
  have hMr1 : (2 : ℝ) ^ 23 ≤ M := by exact_mod_cast hM1
  have hMr2 : (M : ℝ) + 1 ≤ 2 ^ 24 := by
    have : M + 1 ≤ 2 ^ 24 := hM2
    exact_mod_cast this
  set v := (M : ℝ) * s with hvdef
  have hv0 : 0 < v := by positivity
  have hvK : 2 ^ 23 * s ≤ v := by simp only [v]; nlinarith only [hMr1, hs0]
  have hvb : v ≤ 2 ^ 24 * s - s := by simp only [v]; nlinarith only [hMr2, hs0]
  have ha := artanh_near hv0.le hv
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  have hv2 : v ^ 2 ≤ 1 / 2 ^ 26 := by
    calc v ^ 2 ≤ (1 / 2 ^ 13) ^ 2 := by gcongr
      _ = _ := by norm_num
  have hv3 : v ^ 3 ≤ v / 2 ^ 26 := by
    have : v ^ 3 = v * v ^ 2 := by ring
    rw [this, le_div_iff₀ (by norm_num)]
    nlinarith only [hv2, hv0]
  have hvs : v / 2 ^ 26 < s / 4 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; linarith only [hvb, hs0]
  set F := Real.artanh v
  have hF0 : 0 < F := by
    have : v / 2 ^ 26 < v := by linarith only [hv0]
    linarith only [a1, hv3, this]
  have hb : 16 / 2 ^ 53 * F ≤ s / 2 ^ 20 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith only [a2, hv3, hvb, hs0]
  have hb0 : 0 ≤ 16 / 2 ^ 53 * F := by positivity
  have hb30 : 16 / 2 ^ 53 * F ≤ F / 2 ^ 30 := by linarith only [hF0]
  have hs20 : s / 2 ^ 20 < s / 16 := by linarith only [hs0]
  unfold GoodA; rw [abs_of_pos hF0]
  by_cases hFK : (2 : ℝ) ^ KB ≤ F
  · refine good_of_near (KB := KB) (by omega) hFK (by rw [hK1]; linarith only [a2, hv3, hvs, hvb, hs0])
      hb0 hb30 (N := M) ?_
    intro z hz
    rw [← hs, ← hvdef, abs_lt]
    rcases hz with rfl | rfl <;> constructor <;> linarith only [a1, a2, hv3, hvs, hb, hb0, hs20, hs0]
  · push Not at hFK
    obtain ⟨d, hd⟩ : ∃ d : ℕ, s = 2 ^ d * 2 ^ ulpE (KB - 1) := by
      refine ⟨(ulpE KB - ulpE (KB - 1)).toNat, ?_⟩
      rw [hs, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; unfold ulpE; omega
    have hu : s / 2 ≤ 2 ^ ulpE (KB - 1) := by
      have : (2 : ℝ) ^ (ulpE KB - 1) ≤ 2 ^ ulpE (KB - 1) :=
        zpow_le_zpow_right₀ (by norm_num) (by unfold ulpE; omega)
      rw [zpow_sub_one₀ (by norm_num), ← hs] at this; linarith only [this]
    have hK0 : (2 : ℝ) ^ (KB - 1) = 2 ^ 22 * s := by
      rw [zpow_sub_one₀ (by norm_num), hKs]; ring
    refine good_of_near (KB := KB - 1) (by omega) ?_ (by rw [show KB - 1 + 1 = KB by ring]; exact hFK)
      hb0 hb30 (N := M * 2 ^ d) ?_
    · rw [hK0]
      have : v / 2 ^ 26 ≤ v / 2 := by linarith only [hv0]
      linarith only [a1, hv3, hvK, this]
    · intro z hz
      have e : ((M * 2 ^ d : ℕ) : ℝ) * 2 ^ ulpE (KB - 1) = v := by
        rw [hvdef, hd]; push_cast; ring
      rw [e, abs_lt]
      -- `F < 2^KB` here: `v = 2^KB`
      have hM : M = 2 ^ 23 := by
        have h1 : v < 2 ^ 23 * s + s := by linarith only [a1, hv3, hvs, hFK, hKs, hs0]
        have : (M : ℝ) * s < (2 ^ 23 + 1) * s := by rw [hvdef] at h1; linarith only [h1]
        have : (M : ℝ) < 2 ^ 23 + 1 := lt_of_mul_lt_mul_right this hs0.le
        have : M < 2 ^ 23 + 1 := by exact_mod_cast this
        omega
      have h8 : v / 2 ^ 26 ≤ s / 8 := by
        rw [hvdef, hM]; push_cast; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith only [hs0]
      rcases hz with rfl | rfl <;> constructor <;>
        linarith only [a1, a2, hv3, h8, hb, hb0, hs20, hs0, hu]

/-- A subnormal binary32 `v = F·2^-149`: `artanh v ± b` round to `v`. -/
theorem atanh_small_sub {F : ℕ} (hF : F < 2 ^ 23) {K : ℤ} (hK : K = -149) :
    GoodA (F * 2 ^ K) := by
  set s : ℝ := 2 ^ K with hs
  have hs0 : 0 < s := two_zpow_pos' _
  have hs1 : s ≤ 1 / 2 ^ 43 := by
    have : (2 : ℝ) ^ K ≤ 2 ^ (-(43 : ℕ) : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_neg, zpow_natCast] at this
    simpa using this
  have hFr : (F : ℝ) + 1 ≤ 2 ^ 23 := by
    have : F + 1 ≤ 2 ^ 23 := hF
    exact_mod_cast this
  set v := (F : ℝ) * s
  have hv0 : 0 ≤ v := by positivity
  have hvs : v ≤ 2 ^ 23 * s := by simp only [v]; nlinarith only [hFr, hs0]
  have hv1 : v ≤ 1 / 2 ^ 20 := by
    calc v ≤ 2 ^ 23 * s := hvs
      _ ≤ 2 ^ 23 * (1 / 2 ^ 43) := by gcongr
      _ = _ := by norm_num
  obtain ⟨a1, a2⟩ := abs_le.1 (artanh_near hv0 (by linarith only [hv1]))
  have hv3 : v ^ 3 ≤ s / 2 ^ 8 := by
    have h2 : v ^ 2 ≤ 1 / 2 ^ 40 := by
      calc v ^ 2 ≤ (1 / 2 ^ 20) ^ 2 := by gcongr
        _ = _ := by norm_num
    have : v ^ 3 = v * v ^ 2 := by ring
    rw [this, le_div_iff₀ (by norm_num)]
    nlinarith only [h2, hv0, hvs, hs0]
  have hA0 : 0 ≤ Real.artanh v := Real.artanh_nonneg hv0
  have hb : 16 / 2 ^ 53 * Real.artanh v ≤ s / 2 ^ 8 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith only [a2, hv3, hvs, hs0]
  have hb0 : 0 ≤ 16 / 2 ^ 53 * Real.artanh v := by positivity
  have hg : OnGrid (((F : ℤ) : ℝ) * 2 ^ K) :=
    onGrid_of_int_le _ _ (by rw [Int.abs_natCast]; omega) (by omega)
  have hr : ∀ z, |z - v| < s / 2 → Model.roundAt fmt z = v := fun z hz => by
    have := roundAt_eq_of_near (roundAt_mul_of_le z (K := K) (by omega)) hg (by push_cast; exact hz)
    simpa using this
  unfold GoodA; rw [abs_of_nonneg hA0]
  rw [hr, hr] <;> rw [abs_lt] <;> constructor <;> linarith only [a1, a2, hv3, hb, hb0, hs0]

end Mathri.Asinh.F32.CR
