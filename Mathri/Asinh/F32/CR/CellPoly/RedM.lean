/-
The reduction of the CellPoly logarithm in any rounding mode (`cpRedM_spec`): for
`2^-13 ≤ u ≤ 2^130`, with `v = rnd(1 + u)`, `k` and `j` its fields (`Mathri.Asinh.cpBits`) and
`T = 2^k·t_j`, `t_j = 1 + j/128`,

* `1 + u = T·(1 + ρ)` with `-2^-52 ≤ ρ ≤ 1/128`;
* `T - 1` rounds exactly for `k = 0`, and within `2^k·eδ`, `eδ ≤ 2^-51`, otherwise;
* `N = u - rnd(T - 1)` is exact (Sterbenz, or `T = 1`), and so is `N·2^-k` (`N` is a multiple of
  `2^-65`);
* `r = rnd(N·2^-k·IT[j])` is within `3.1·2^-53·|ρ| + 1.001·eδ` of `ρ` (`|t_j·IT[j] - 1| ≤ 2^-53`).
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.Red
public import Mathri.Asinh.F32.CR.CellPoly.Tab
public import Mathri.Asinh.F32.AnyMode.Ops
import Mathri.F64.Exact
import Mathri.F64.FastSum
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The word of `v = rnd(1 + u)`. -/
noncomputable def cpVb (m : Mode) (u : Binary64) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (add64M m (f64w wOne64) u))

/-- The table entry at the index `j` of the word. -/
theorem cpTab_eq {T : List (BitVec 64)} {vb : BitVec 64} {j : ℕ} (hlen : T.length = 128)
    (hidx : (((vb >>> 45).setWidth 32 &&& 127#32 : BitVec 32)).toNat = j) (hj : j < 128) :
    cpTab T vb = ExecFloat.Binary.ofNatBits (T.getD j 0).toNat := by
  unfold cpTab; rw [hidx, hlen, Nat.mod_eq_of_lt hj]

/-- `n·2^K` on the grid for an integer `n`, as a real. -/
private theorem grid_int (n : ℤ) (K : ℤ) (hn : |n| < 2 ^ 53) (hK : -1074 ≤ K) :
    OnGrid ((n : ℝ) * 2 ^ K) := onGrid_of_int n K hn hK

/-- A multiple of `2^-65` on the grid stays on the grid scaled by `2^-k`, `k ≤ 131`. -/
private theorem grid_scale {N : ℝ} (hN : OnGrid N) (hm : IsMul (-65) N) {k : ℕ} (hk : k ≤ 131) :
    OnGrid (N * (1 / 2 ^ k)) := by
  obtain ⟨M, e, hMe, hM, he⟩ := hN
  by_cases hek : -1074 + 131 ≤ e
  · refine ⟨M, e - k, ?_, hM, by omega⟩
    rw [hMe, zpow_sub₀ (by norm_num), zpow_natCast]; ring
  · rcases hm.ge with h0 | h0
    · rw [h0, zero_mul]; exact onGrid_zero
    · exfalso
      have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-944 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : |(M : ℝ)| < 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hM
      have h3 : |N| < 2 ^ 53 * 2 ^ (-944 : ℤ) := by
        rw [hMe, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
        calc |(M : ℝ)| * 2 ^ e ≤ |(M : ℝ)| * 2 ^ (-944 : ℤ) :=
              mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ < 2 ^ 53 * 2 ^ (-944 : ℤ) := mul_lt_mul_of_pos_right h2 (zpow_pos (by norm_num) _)
      have : (2 : ℝ) ^ 53 * 2 ^ (-944 : ℤ) < 2 ^ (-65 : ℤ) := by norm_num
      linarith only [h0, h3, this]

/-- The bounds of `1 + u` from those of `v = rnd(1 + u)`. -/
private theorem cp_strict (m : Mode) {U V K : ℝ} {k j : ℕ} (hK : K = 2 ^ k) (hj : j < 128)
    (hv : V = Model.roundAt fmt (1 + U) m) (h1 : K * (1 + j / 128) ≤ V)
    (h2 : V < K * (1 + (j + 1) / 128)) :
    K * (1 + j / 128) - K / 2 ^ 52 < 1 + U ∧ 1 + U < K * (1 + (j + 1) / 128) := by
  have eK : K = (2 : ℝ) ^ ((k : ℤ) - 7) * 2 ^ 7 := by
    rw [hK, zpow_sub₀ (by norm_num), zpow_natCast]; norm_num
  have eK' : K = (2 : ℝ) ^ ((k : ℤ) - 52) * 2 ^ 52 := by
    rw [hK, zpow_sub₀ (by norm_num), zpow_natCast]; norm_num
  constructor
  · by_contra hc
    push Not at hc
    have hg : OnGrid (K * (1 + j / 128) - K / 2 ^ 52) := by
      have := grid_int (2 ^ 45 * (128 + j) - 1) ((k : ℤ) - 52) (by
        rw [abs_lt]; constructor <;> push_cast <;> omega) (by omega)
      convert this using 1
      rw [eK']; push_cast; ring
    have := Model.roundAt_mono fmt hc m
    rw [roundAtM_of_onGrid m hg, ← hv] at this
    have hK0 : 0 < K := by rw [hK]; positivity
    linarith only [this, h1, hK0]
  · by_contra hc
    push Not at hc
    have hg : OnGrid (K * (1 + (j + 1) / 128)) := by
      have := grid_int (128 + j + 1) ((k : ℤ) - 7) (by
        rw [abs_lt]; constructor <;> push_cast <;> omega) (by omega)
      convert this using 1
      rw [eK]; push_cast; ring
    have := Model.roundAt_mono fmt hc m
    rw [roundAtM_of_onGrid m hg, ← hv] at this
    linarith only [this, h2]

/-- `T - 1` is a multiple of `2^-7`. -/
private theorem cp_T_isMul {k j : ℕ} : IsMul (-7) ((2 : ℝ) ^ k * (1 + j / 128) - 1) := by
  refine IsMul.sub (IsMul.mono ⟨128 + j, ?_⟩ (show (-7 : ℤ) ≤ (k : ℤ) - 7 by omega))
    (IsMul.one (by norm_num))
  rw [zpow_sub₀ (by norm_num), zpow_natCast]; push_cast; ring

/-- `r` against `ρ`, on real numbers. -/
private theorem cp_r_real {U T1 K Tv ρ δ eδ it R0 r tj : ℝ} (hK : 0 < K) (hTv : Tv = K * tj)
    (hρ : 1 + U = Tv * (1 + ρ)) (hδ : |Tv - 1 - T1| ≤ K * eδ) (he : 0 ≤ eδ) (hδd : δ = Tv - 1 - T1)
    (hR0 : R0 = (U - T1) * (1 / K)) (hit0 : 0 < it) (hit1 : it ≤ 1) (hitE : |tj * it - 1| ≤ 1 / 2 ^ 53)
    (hr : |r - R0 * it| ≤ |R0 * it| / 2 ^ 52 + 1 / 2 ^ 1000) :
    |r - ρ| ≤ 31 / 10 / 2 ^ 53 * |ρ| + 1001 / 1000 * eδ + 1 / 2 ^ 999 := by
  have e1 : R0 * it - ρ = (tj * it - 1) * ρ + δ / K * it := by
    rw [hR0, hδd]
    have : U - T1 = Tv * ρ + (Tv - 1 - T1) := by linarith only [hρ]
    rw [this, hTv]; field_simp; ring
  have h2 : |δ / K| ≤ eδ := by
    rw [abs_div, abs_of_pos hK, div_le_iff₀ hK, hδd]; linarith only [hδ]
  have h3 : |(tj * it - 1) * ρ| ≤ 1 / 2 ^ 53 * |ρ| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hitE (abs_nonneg _)
  have h4 : |δ / K * it| ≤ eδ * 1 := by
    rw [abs_mul, abs_of_pos hit0]; exact mul_le_mul h2 hit1 hit0.le he
  have h5 : |R0 * it - ρ| ≤ 1 / 2 ^ 53 * |ρ| + eδ := by
    rw [e1]; have := abs_add_le ((tj * it - 1) * ρ) (δ / K * it); linarith only [this, h3, h4]
  have h6 : |R0 * it| ≤ |ρ| + 1 / 2 ^ 53 * |ρ| + eδ := by
    have := abs_le_of_sub h5; linarith only [this]
  have h7 := abs_sub_le r (R0 * it) ρ
  have hρ0 := abs_nonneg ρ
  linarith only [h7, hr, h5, h6, hρ0, he]

/-- `T - 1` rounds with an error `2^k·eδ`: none for `k = 0` (a multiple of `2^-7` below `1`). -/
private theorem cp_T1 (m : Mode) {T : Binary64} {k j : ℕ} (hk : k ≤ 131) (hj : j < 128)
    (fT : Fin64 T) (vT : val T = 2 ^ k * (1 + j / 128)) :
    Fin64 (sub64M m T (f64w wOne64)) ∧
      val (sub64M m T (f64w wOne64)) = Model.roundAt fmt (2 ^ k * (1 + j / 128) - 1) m ∧
      ∃ eδ : ℝ, 0 ≤ eδ ∧ (k = 0 → eδ = 0) ∧ eδ ≤ 2 / 2 ^ 52 ∧
      |val (sub64M m T (f64w wOne64)) - (2 ^ k * (1 + j / 128) - 1)| ≤ 2 ^ k * eδ := by
  obtain ⟨f1, v1⟩ : Fin64 (f64w wOne64) ∧ val (f64w wOne64) = 1 := wOne64_spec
  have hj' : (j : ℝ) ≤ 127 := by exact_mod_cast (show j ≤ 127 by omega)
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hK1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hK131 : (2 : ℝ) ^ k ≤ 2 ^ 131 := pow_le_pow_right₀ (by norm_num) hk
  have hTvK : (2 : ℝ) ^ k ≤ 2 ^ k * (1 + j / 128) :=
    le_mul_of_one_le_right (by positivity) (by linarith only [hj0])
  have hTv2 : (2 : ℝ) ^ k * (1 + j / 128) ≤ 2 * 2 ^ k := by
    rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left (by linarith only [hj']) (by positivity)
  have hTb : |val T - val (f64w wOne64)| ≤ 2 ^ (1023 : ℤ) := by
    rw [vT, v1]
    have b : (2 : ℝ) * 2 ^ 131 ≤ 2 ^ (1023 : ℤ) := by norm_num
    rw [abs_le]; constructor <;> linarith only [hTvK, hTv2, hK1, hK131, b]
  obtain ⟨fT1, vT1⟩ := subM_spec m fT f1 hTb
  rw [vT, v1] at vT1
  refine ⟨fT1, vT1, ?_⟩
  by_cases hk0 : k = 0
  · refine ⟨0, le_rfl, fun _ => rfl, by norm_num, ?_⟩
    have hg : OnGrid ((2 : ℝ) ^ k * (1 + j / 128) - 1) := by
      have := onGrid_of_int j (-7) (by rw [abs_lt]; constructor <;> push_cast <;> omega)
        (by norm_num)
      convert this using 1; rw [hk0]; norm_num; ring
    rw [vT1, roundAtM_of_onGrid m hg, sub_self, abs_zero, mul_zero]
  · refine ⟨2 / 2 ^ 52, by norm_num, fun h => absurd h hk0, le_rfl, ?_⟩
    have hK2 : (2 : ℝ) ≤ 2 ^ k := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have h := roundAtM_err m ((2 : ℝ) ^ k * (1 + j / 128) - 1)
    rw [← vT1, abs_of_nonneg (show (0 : ℝ) ≤ 2 ^ k * (1 + j / 128) - 1 by
      linarith only [hTvK, hK1])] at h
    have hu' : 2 * F64.u = 1 / 2 ^ 52 := by norm_num
    have hη : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num
    rw [hu'] at h
    have : (2 : ℝ) ^ k * (2 / 2 ^ 52) = 2 * 2 ^ k / 2 ^ 52 := by ring
    rw [this]
    linarith only [h, hη, hTv2, hK2]

/-- `R0 = (u - T1)·2^-k` is exact. -/
private theorem cp_R0 (m : Mode) {u T1 S : Binary64} {k : ℕ} (hk : k ≤ 131) (fu : Fin64 u)
    (hu0 : 1 / 2 ^ 13 ≤ val u) (fT1 : Fin64 T1) (hT1m : IsMul (-65) (val T1))
    (hNg : OnGrid (val u - val T1)) (hNb : |val u - val T1| ≤ 2 ^ 1000) (fS : Fin64 S)
    (vS : val S = 1 / 2 ^ k) :
    Fin64 (mul64M m (sub64M m u T1) S) ∧
      val (mul64M m (sub64M m u T1) S) = (val u - val T1) * (1 / 2 ^ k) := by
  obtain ⟨fN, vN⟩ := subE m fu fT1 hNb hNg
  have hUm : IsMul (-65) (val u) := by
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fu) (-13) (by
      rw [abs_of_pos (by linarith only [hu0])]; norm_num; linarith only [hu0])
    exact ⟨n, hn.trans (by norm_num)⟩
  have hRg : OnGrid (val (sub64M m u T1) * val S) := by
    rw [vS, vN]
    exact grid_scale hNg (hUm.sub hT1m) hk
  have hKi : (1 : ℝ) / 2 ^ k ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hRb : |val (sub64M m u T1) * val S| ≤ 2 ^ (1023 : ℤ) := by
    rw [vS, vN, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ k)]
    calc |val u - val T1| * (1 / 2 ^ k) ≤ 2 ^ 1000 * 1 :=
          mul_le_mul hNb hKi (by positivity) (by norm_num)
      _ ≤ 2 ^ (1023 : ℤ) := by norm_num
  obtain ⟨fR0, vR0⟩ := mulM_exact m fN fS hRb hRg
  rw [vS, vN] at vR0
  exact ⟨fR0, vR0⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- **The reduction in any mode.** -/
theorem cpRedM_spec (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) {u : Binary64} (fu : Fin64 u)
    (hu0 : 1 / 2 ^ 13 ≤ val u) (hu1 : val u ≤ 2 ^ 130) :
    ∃ (k j : ℕ) (ρ eδ : ℝ), k ≤ 131 ∧ j < 128 ∧
      (cpVb m u >>> 52).toNat = 1023 + k ∧
      cpTab W.LH (cpVb m u) = ExecFloat.Binary.ofNatBits (W.LH.getD j 0).toNat ∧
      cpTab W.LL (cpVb m u) = ExecFloat.Binary.ofNatBits (W.LL.getD j 0).toNat ∧
      1 + val u = 2 ^ k * (1 + j / 128) * (1 + ρ) ∧ -(1 / 2 ^ 52) ≤ ρ ∧ ρ ≤ 1 / 128 ∧
      0 ≤ eδ ∧ (k = 0 → eδ = 0) ∧ eδ ≤ 2 / 2 ^ 52 ∧
      Fin64 (cpRedM m W u (cpVb m u)) ∧
      |val (cpRedM m W u (cpVb m u)) - ρ| ≤
        31 / 10 / 2 ^ 53 * |ρ| + 1001 / 1000 * eδ + 1 / 2 ^ 999 := by
  set U := val u with hUd
  obtain ⟨f1, v1⟩ : Fin64 (f64w wOne64) ∧ val (f64w wOne64) = 1 := wOne64_spec
  have hb1 : |val (f64w wOne64) + U| ≤ 2 ^ (1023 : ℤ) := by
    rw [v1, abs_of_pos (by linarith only [hu0])]
    exact (show 1 + U ≤ 2 ^ 131 by linarith only [hu1]).trans (by norm_num)
  obtain ⟨fv, vv⟩ := addM_spec m f1 fu hb1
  rw [v1] at vv
  have g131 : OnGrid ((2 : ℝ) ^ 131) := by
    have := onGrid_of_int 1 131 (by norm_num) (by norm_num); simpa using this
  obtain ⟨b1, b2⟩ := roundAtM_between m onGrid_one g131 (z := 1 + U) (by linarith only [hu0])
    (by linarith only [hu1])
  have hv1 : 1 ≤ val (add64M m (f64w wOne64) u) := by rw [vv]; exact b1
  have hv2 : val (add64M m (f64w wOne64) u) < 2 ^ 132 := by
    rw [vv]; exact b2.trans_lt (by norm_num)
  obtain ⟨k, j, hk, hj, hsh, hidx, fT, vT, fS, vS, hT1, hT2⟩ := cpBits fv hv1 hv2
  obtain ⟨s1, s2⟩ := cp_strict m rfl hj vv hT1 hT2
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = 2 ^ k := ⟨_, rfl⟩
  obtain ⟨Tv, hTvd⟩ : ∃ Tv : ℝ, Tv = K * (1 + j / 128) := ⟨_, rfl⟩
  rw [← hKd, ← hTvd] at vT s1 hT1
  rw [← hKd] at vS s2
  have hK0 : 0 < K := by rw [hKd]; positivity
  have hK1 : 1 ≤ K := by rw [hKd]; exact one_le_pow₀ (by norm_num)
  have hj' : (j : ℝ) ≤ 127 := by exact_mod_cast (show j ≤ 127 by omega)
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hTvK : K ≤ Tv := by
    rw [hTvd]; exact le_mul_of_one_le_right hK0.le (by linarith only [hj0])
  have hTv2 : Tv < 2 * K := by
    rw [hTvd, mul_comm 2 K]; exact mul_lt_mul_of_pos_left (by linarith only [hj']) hK0
  have s2' : 1 + U < Tv + K / 128 := by
    have : K * (1 + ((j : ℝ) + 1) / 128) = Tv + K / 128 := by rw [hTvd]; ring
    linarith only [s2, this]
  -- `ρ`
  have hTv0 : 0 < Tv := by linarith only [hTvK, hK0]
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = (1 + U) / Tv - 1 := ⟨_, rfl⟩
  have hρ : 1 + U = Tv * (1 + ρ) := by rw [hρd]; field_simp; ring
  have hTρ : Tv * ρ = 1 + U - Tv := by linarith only [hρ, show Tv * (1 + ρ) = Tv + Tv * ρ by ring]
  have hρ1 : -(1 / 2 ^ 52) ≤ ρ := by
    by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_left hc hTv0
    linarith only [this, hTρ, s1, hTvK]
  have hρ2 : ρ ≤ 1 / 128 := by
    by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_left hc hTv0
    linarith only [this, hTρ, s2', hTvK]
  -- the table
  obtain ⟨fIT, -, -, E⟩ := hF.tab j hj
  have eIT : cpTab W.IT (cpVb m u) = _ := cpTab_eq hF.lenIT hidx hj
  have eLH : cpTab W.LH (cpVb m u) = _ := cpTab_eq hF.lenLH hidx hj
  have eLL : cpTab W.LL (cpVb m u) = _ := cpTab_eq hF.lenLL hidx hj
  -- `T - 1`
  obtain ⟨fT1, vT1, eδ, he0, hek, he2, hT1e⟩ := cp_T1 m hk hj fT (by rw [vT, hTvd, hKd])
  rw [← hKd, ← hTvd] at hT1e vT1
  set T1 := sub64M m (ExecFloat.Binary.ofNatBits
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (add64M m (f64w wOne64) u)) &&& wMaskT).toNat)
      (f64w wOne64) with hT1d
  -- `N = u - rnd(T - 1)`, exact
  have hT1lo : Tv - 1 - K * eδ ≤ val T1 := by linarith only [(abs_le.1 hT1e).1]
  have hT1hi : val T1 ≤ Tv - 1 + K * eδ := by linarith only [(abs_le.1 hT1e).2]
  have hKe : K * eδ ≤ 2 * K / 2 ^ 52 := by
    have := mul_le_mul_of_nonneg_left he2 hK0.le; linarith only [this]
  have hKe0 : 0 ≤ K * eδ := mul_nonneg hK0.le he0
  have hNg : OnGrid (U - val T1) := by
    by_cases h00 : k = 0 ∧ j = 0
    · have hT0 : Tv = 1 := by rw [hTvd, hKd, h00.1, h00.2]; norm_num
      have he : eδ = 0 := hek h00.1
      have : val T1 = 0 := by
        rw [he, mul_zero, hT0, sub_self, sub_zero] at hT1e; exact abs_nonpos_iff.1 hT1e
      rw [this, sub_zero]; exact onGrid_val fu
    · have hsep : 1 + K / 128 + 2 * (K * eδ) ≤ Tv ∧ 1 + K * eδ + 2 * K / 2 ^ 52 ≤ Tv := by
        by_cases hk0 : k = 0
        · have hj1 : 1 ≤ j := by omega
          have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
          have hK : K = 1 := by rw [hKd, hk0]; norm_num
          rw [hek hk0, mul_zero, hTvd, hK]
          constructor <;> linarith only [this]
        · have hK2 : 2 ≤ K := by
            rw [hKd]; calc (2 : ℝ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
          constructor <;> linarith only [hK2, hTvK, hKe]
      have := sterbenz (onGrid_val fu) (onGrid_val fT1)
        (by linarith only [s2', hT1lo, hsep.1]) (by linarith only [s1, hT1hi, hsep.2])
      rw [← this]; exact onGrid_roundAt _
  have hNb : |U - val T1| ≤ 2 ^ 1000 := by
    rw [abs_le]; constructor <;> linarith only [hT1lo, hT1hi, s1, s2', hu1, hu0, hK0, hKe, hKe0,
      hTv2, hTvK, hK1]
  -- `N·2^-k`, exact
  have hT1m : IsMul (-65) (val T1) := by
    have hm : IsMul (-7) (Tv - 1) := by rw [hTvd, hKd]; exact cp_T_isMul
    have : val T1 = Model.roundAt fmt (Tv - 1) m := vT1
    rw [this]
    exact (roundM_isMul m (by norm_num) hm).mono (by norm_num)
  set Sw := (ExecFloat.Binary.ofNatBits
      ((2046#64 - (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (add64M m (f64w wOne64) u)) >>> 52))
        <<< 52).toNat : Binary64) with hSwd
  obtain ⟨fR0, vR0⟩ := cp_R0 m hk fu hu0 fT1 hT1m hNg hNb fS (by rw [vS, hKd])
  rw [← hKd] at vR0
  set N := sub64M m u T1 with hNd
  have hKi : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK1
  -- `r`
  set it := val (ExecFloat.Binary.ofNatBits (W.IT.getD j 0).toNat : Binary64) with hitd
  have hR0b : |val (mul64M m N Sw) * it| ≤ 2 ^ 1000 := by
    have e : val (mul64M m N Sw) = (U - val T1) * (1 / K) := vR0
    rw [e, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / K), abs_of_pos E.it0]
    calc |U - val T1| * (1 / K) * it ≤ 2 ^ 1000 * 1 * 1 :=
          mul_le_mul (mul_le_mul hNb hKi (by positivity) (by norm_num)) E.it1 E.it0.le
            (by norm_num)
      _ = 2 ^ 1000 := by norm_num
  obtain ⟨fr, er, -⟩ := mulS m fR0 fIT le_rfl hR0b
  have hdef : cpRedM m W u (cpVb m u) =
      mul64M m (mul64M m N Sw) (ExecFloat.Binary.ofNatBits (W.IT.getD j 0).toNat) := by
    unfold cpRedM; rw [eIT]; rfl
  refine ⟨k, j, ρ, eδ, hk, hj, hsh, eLH, eLL, by rw [← hKd, ← hTvd, hρ], hρ1, hρ2, he0, hek,
    he2, ?_, ?_⟩
  · rw [hdef]; exact fr
  · rw [hdef]
    have er' : |val (mul64M m (mul64M m N Sw) (ExecFloat.Binary.ofNatBits (W.IT.getD j 0).toNat)) -
        val (mul64M m N Sw) * it| ≤ |val (mul64M m N Sw) * it| / 2 ^ 52 + 1 / 2 ^ 1000 := er
    exact cp_r_real hK0 hTvd hρ (by rw [abs_sub_comm]; exact hT1e) he0 rfl vR0 E.it0 E.it1 E.itE er'

end Mathri.Asinh
