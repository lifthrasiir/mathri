/-
The reduction `h = (a - t)/(1 + a·t)` of the two-stage binary64 `atan` and `atanpi` with FMA, for a
table point `t` within `2^-7·a` of `a` with `a - t` exact: with `dh = fma(a, t, 1)`,
`dl = fma(a, t, 1 - dh)`, `zh = (a - t)/dh`, `R = 1/dh` and
`res = fma(-zh, dl, fma(-zh, dh, a - t))`, every operation is finite, `zh` is within `2^-50·|h|` of
`h` and `zh + R·res` within `2^-97·|h|` (`a64ZRed`).
-/
module

public import Mathri.Atan.F64.Kernel
import Mathri.Atan.F64.CR.XKerQ
import Mathri.Atan.F64.CoreW
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Split

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.NoFma FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `1 - v` is a binary64 value for a binary64 value `1 ≤ v ≤ 2^17`. -/
private theorem onGrid_one_sub {v : ℝ} (hv : OnGrid v) (h1 : 1 ≤ v) (h2 : v ≤ 2 ^ 17) :
    OnGrid (1 - v) := by
  have hv0 : 0 < v := by linarith only [h1]
  obtain ⟨E, hE1, hE2⟩ := exists_binade hv0.ne'
  rw [abs_of_pos hv0] at hE1 hE2
  have hE0 : 0 ≤ E := by
    by_contra hc
    have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_zero] at this
    linarith only [this, hE2, h1]
  have hE17 : E ≤ 17 := by
    by_contra hc
    have : (2 : ℝ) ^ (18 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this
    linarith only [this, hE1, h2]
  obtain ⟨n, hn⟩ := exists_int_of_le hv E (by rwa [abs_of_pos hv0])
  have hm : IsMul (E - 52) (1 - v) := IsMul.sub (IsMul.one (by omega)) ⟨n, hn⟩
  refine onGrid_isMul (by omega) hm (B := v - 1) (by rw [abs_sub_comm, abs_of_nonneg (by
    linarith only [h1])]) ?_
  rw [show E - 52 + 53 = E + 1 by ring]
  linarith only [hE2]

/-- The head and the residual of the quotient. -/
def a64ZH (a t : Binary64) : Binary64 := (a - t) / ExecFloat.Binary.fma a t (d64 wOne64)

/-- `1/dh`. -/
def a64ZR (a t : Binary64) : Binary64 := d64 wOne64 / ExecFloat.Binary.fma a t (d64 wOne64)

def a64ZRes (a t : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (-a64ZH a t)
    (ExecFloat.Binary.fma a t (d64 wOne64 - ExecFloat.Binary.fma a t (d64 wOne64)))
    (ExecFloat.Binary.fma (-a64ZH a t) (ExecFloat.Binary.fma a t (d64 wOne64)) (a - t))

set_option maxHeartbeats 1000000 in
/-- **The reduction.** -/
theorem a64ZRed {a t : Binary64} (fa : Fin64 a) (ft : Fin64 t) (hQ0 : 129 / 32768 ≤ val a)
    (hq1 : val a < 255) (hQt : |val a - val t| ≤ val a / 2 ^ 7) (hg : OnGrid (val a - val t))
    (ht0 : 1 / 256 < val t) (ht1 : val t ≤ 256) :
    Fin64 (a64ZH a t) ∧ Fin64 (a64ZR a t) ∧ Fin64 (a64ZRes a t) ∧
      |val (a64ZR a t)| ≤ 8 ∧ |val (a64ZRes a t)| ≤ 2 ^ 30 ∧
      |val (a64ZH a t) - (val a - val t) / (1 + val a * val t)| ≤
        |(val a - val t) / (1 + val a * val t)| / 2 ^ 50 + 1 / 2 ^ 200 ∧
      |val (a64ZH a t) + val (a64ZR a t) * val (a64ZRes a t) -
          (val a - val t) / (1 + val a * val t)| ≤
        |(val a - val t) / (1 + val a * val t)| / 2 ^ 97 + 1 / 2 ^ 160 := by
  unfold a64ZRes a64ZH a64ZR
  obtain ⟨f1, v1⟩ := wOne64_spec
  have hQp : 0 < val a := by linarith only [hQ0]
  have htp : 0 < val t := by linarith only [ht0]
  have ha1 : |val a| ≤ 255 := by rw [abs_of_pos hQp]; linarith only [hq1]
  have ht1' : |val t| ≤ 256 := by rw [abs_of_pos htp]; exact ht1
  have h1a : |val (d64 wOne64)| ≤ 1 := by rw [v1]; norm_num
  -- `n = a - t`, exact
  obtain ⟨fn, hnv⟩ := sub_ex fa ft hg (hQt.trans (by linarith only [hq1]))
  have hna : |val (a - t)| ≤ 2 := by rw [hnv]; exact hQt.trans (by linarith only [hq1])
  -- `dh = RN(a·t + 1) ≥ 1`
  have hat : 0 ≤ val a * val t := (mul_pos hQp htp).le
  obtain ⟨gdh, edh, adh⟩ := rn_fma fa ft f1 ha1 ht1' h1a (by norm_num)
  rw [v1] at edh
  have hdh1 : 1 ≤ val (ExecFloat.Binary.fma a t (d64 wOne64)) := by
    rw [fma_val gdh, v1]; exact rn_ge onGrid_one (by linarith only [hat])
  have hdh2 : val (ExecFloat.Binary.fma a t (d64 wOne64)) ≤ 2 ^ 17 := by
    have := (abs_le.1 adh).2; linarith only [this]
  generalize ExecFloat.Binary.fma a t (d64 wOne64) = dh at *
  -- `1 - dh`, exact
  obtain ⟨gom, vom⟩ := sub_ex f1 gdh (by rw [v1]; exact onGrid_one_sub (onGrid_val gdh) hdh1 hdh2)
    (by rw [v1, abs_le]; constructor <;> linarith only [hdh1, hdh2])
  rw [v1] at vom
  have hom : |val (d64 wOne64 - dh)| ≤ 2 ^ 17 := by
    rw [vom, abs_le]; constructor <;> linarith only [hdh1, hdh2]
  -- `dl = RN(a·t + (1 - dh))`
  obtain ⟨gdl, edl, adl⟩ := rn_fma fa ft gom ha1 ht1' hom (by norm_num)
  rw [vom] at edl
  generalize ExecFloat.Binary.fma a t (d64 wOne64 - dh) = dl at *
  have hdh12 : 1 / 2 ≤ val dh := by linarith only [hdh1]
  have hdha : |val dh| ≤ 2 ^ 17 := by rw [abs_of_pos (by linarith only [hdh1])]; exact hdh2
  -- `zh = RN(n/dh)`, `R = RN(1/dh)`
  obtain ⟨gzh, ezh, azh⟩ := rn_div fn gdh hna hdh12 (by norm_num)
  obtain ⟨gR, eR, aR⟩ := rn_div f1 gdh h1a hdh12 (by norm_num)
  rw [v1] at eR
  generalize (a - t) / dh = zh at *
  generalize d64 wOne64 / dh = R at *
  -- `r1 = RN(n - zh·dh)`
  have gnz := neg_fin gzh
  have anz : |val (-zh)| ≤ 2 * (2 * 2) + 1 := by rw [val_neg gzh, abs_neg]; exact azh
  obtain ⟨gr1, er1, ar1⟩ := rn_fma gnz gdh fn anz hdha hna (by norm_num)
  rw [val_neg gzh, show -val zh * val dh + val (a - t) = val (a - t) - val zh * val dh by ring]
    at er1
  generalize ExecFloat.Binary.fma (-zh) dh (a - t) = r1 at *
  -- `res = RN(r1 - zh·dl)`
  obtain ⟨gr, er, ar⟩ := rn_fma gnz gdl gr1 anz adl ar1 (by norm_num)
  rw [val_neg gzh, show -val zh * val dl + val r1 = val r1 - val zh * val dl by ring] at er
  generalize ExecFloat.Binary.fma (-zh) dl r1 = r at *
  -- the quotient
  rw [hnv] at ezh er1
  have hD1 : 1 ≤ 1 + val a * val t := by linarith only [hat]
  have hD2 : 1 + val a * val t ≤ 2 ^ 17 := by
    have := mul_le_mul ha1 ht1' (abs_nonneg _) (by norm_num)
    rw [abs_of_pos hQp, abs_of_pos htp] at this
    linarith only [this]
  have hHn : |(val a - val t) / (1 + val a * val t)| ≤ 2 := by
    have hD0 : (0 : ℝ) < 1 + val a * val t := by linarith only [hD1]
    rw [abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
    have := hQt.trans (show val a / 2 ^ 7 ≤ 2 by linarith only [hq1])
    nlinarith only [this, hD1]
  have ed' : |val dh - (1 + val a * val t)| ≤
      1 / 9007199254740992 * |1 + val a * val t| + 1 / 2 ^ 200 := by
    have := weaken_η edh; rwa [add_comm (val a * val t)] at this
  have edl' : |val dl - (1 + val a * val t - val dh)| ≤
      1 / 9007199254740992 * |1 + val a * val t - val dh| + 1 / 2 ^ 200 := by
    have := weaken_η edl
    rwa [show val a * val t + (1 - val dh) = 1 + val a * val t - val dh by ring] at this
  have hz := kx_zh hD1 hdh1 ed' (weaken_η ezh)
  have hzz := kx_quot hD1 hD2 hdh1 hHn ed' edl' (weaken_η ezh) (weaken_η eR) (weaken_η er1)
    (q := val zh * val dl) (zl := val R * val r) (by rw [sub_self, abs_zero]; positivity)
    (weaken_η er) (by rw [sub_self, abs_zero]; positivity)
  exact ⟨gzh, gR, gr, aR.trans (by norm_num), ar.trans (by norm_num), hz, hzz⟩

end Mathri.Atan
