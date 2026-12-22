/-
The numbers of the binary32 powers within `2^N` ulp (`Mathri.Pow.PzBoundT`) for the roundings of
`Mathri.Rootn` and `Mathri.Compoundn`, `τ = 2^-22` (`y` is `1/(float)n` or `(float)n`, `t = y·L`):

* `pzBoundT14`: `N = 14`, a `log2` kernel within `ρ ≤ 2^-17` and a `2^r` kernel within `100·2^-24`;
  `a = 11600·2^-24` (`log 2·126·(2^-17 + 2^-22) < 11530·2^-24`).
* `pzBoundT10`: `N = 10`, `ρ ≤ 2^-22` and `ε ≤ 100·2^-24`; `a = 700·2^-24`.
-/
module

public import Mathri.Pow.F32.PnSpecR

@[expose] public section

namespace Mathri.Pow

theorem pzBoundT14 {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2 ^ 17) (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 2 ^ 8)
    (hε : ε ≤ 100 / 2 ^ 24) : PzBoundT (1 / 2 ^ 22) ρ ε 14 where
  ρ0 := hρ0
  ρ1 := hρ.trans (by norm_num)
  τ0 := by norm_num
  τ1 := by norm_num
  ε0 := hε0
  ε8 := hε8
  N0 := by norm_num
  a := ⟨11600 / 2 ^ 24, by linarith only [hρ], by norm_num, by nlinarith only [hε, hε0]⟩

theorem pzBoundT10 {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2 ^ 22) (hε0 : 0 ≤ ε) (hε8 : ε ≤ 1 / 2 ^ 8)
    (hε : ε ≤ 100 / 2 ^ 24) : PzBoundT (1 / 2 ^ 22) ρ ε 10 where
  ρ0 := hρ0
  ρ1 := hρ.trans (by norm_num)
  τ0 := by norm_num
  τ1 := by norm_num
  ε0 := hε0
  ε8 := hε8
  N0 := by norm_num
  a := ⟨700 / 2 ^ 24, by linarith only [hρ], by norm_num, by nlinarith only [hε, hε0]⟩

end Mathri.Pow
