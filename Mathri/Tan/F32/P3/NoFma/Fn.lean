/-
The rational `tanf` of `Mathri.Tan.tanRatFullIR` without FMA: the Cody–Waite reduction modulo π/2
with the quotient `t = x·ip + 1.5·2^23` (the product rounded first) and each step `acc + kf·p` a
product and a sum (the products exact, constants of few bits), the kernel `r·P(r²)/Q(r²)` by
`hornerM`, and above the cutoff the program of an FMA-free `tanf` (`slow`).

The reduction is `Mathri.Tan.tanRedG_spec`, the quotient step `Mathri.Tan.tanQuot_spec`.
-/
module

public import Mathri.Tan.F32.P3.RatFn
public import Mathri.Tan.Promise
public import Mathri.Sin.F32.NoFma.Cut
public import Mathri.Sinh.F32.NoFma.OddPolyKer

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.Sin.Nf Mathri.Sinh.NoFma Mathri.F32 Mathri.IR Mathri.Kernel Mathri.Real
  FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## The program -/

/-- The Cody–Waite path on `x` (variable 0), its tiny inputs by a select: `tanRatCWIR` without
FMA. -/
def tanRatNfCWIR (R : RatParams) : Exp [.f32] .f32 :=
  .note (.rem
      "tan x, |x| below the cutoff: reduce by pi/2, then r*P(r^2)/Q(r^2).") <|
  .let_ "y"
    (.note (.rem "\nk = x*2/pi rounded; the low bits of t = x*2/pi + 1.5*2^23 are k.") <|
     .let_ "t" (.add (.mul (v# 0) (.f32 R.wIP)) (.f32 R.wSH))
    (.let_ "k" (.sub (v# 0) (.f32 R.wSH))
    (.note (.rem
         "r = x - k*pi/2 without FMA: the parts of pi/2 are short, products with k exact.") <|
     .let_ "r" (.add (.mul (v# 0) (.f32 R.wP3))
              (.add (.mul (v# 0) (.f32 R.wP2))
                (.add (.mul (v# 0) (.f32 R.wP1)) (v# 2))))
    (.note (.rem "\ntan r ~ n / d with n = r*P(r^2), d = Q(r^2).") <|
     .let_ "n" (oddPolyMIR R.wa R.was)
    (.let_ "d" (.let_ "s" (.mul (v# 1) (v# 1)) (hornerMIR R.wONE R.wbs))
    (.note (.rem "k even: tan x = tan r = n/d; k odd: tan x = -cot r = -d/n.") <|
     .let_ "num" (.ite (.ult (.and (.bits (v# 4)) (.word 1#32)) (.word 1#32)) (v# 1) (.neg (v# 0)))
    (.let_ "den" (.ite (.ult (.and (.bits (v# 5)) (.word 1#32)) (.word 1#32)) (v# 1) (v# 2))
      (.div (v# 1) (v# 0)))))))))
    (.note (.rem "\nBelow T, x itself is tan x rounded (chosen by a select).") <|
     .ite (.lt (.abs (v# 1)) (.f32 R.wT)) (v# 1) (v# 0))

/-- The Cody–Waite path as a function of its constants. -/
def tanRatNfF (T IP SH NP1 NP2 NP3 ONE a : Binary32) (as bs : List Binary32) (x : Binary32) :
    Binary32 :=
  if ExecFloat.Binary.abs x < T then x else
    if ExecFloat.Binary.toNatBits (tfNf IP SH x) % 2 = 0 then
      oddPolyM a as (tanRedG (tfNf IP SH) stNf SH NP1 NP2 NP3 x) /
        hornerM (tanRedG (tfNf IP SH) stNf SH NP1 NP2 NP3 x *
          tanRedG (tfNf IP SH) stNf SH NP1 NP2 NP3 x) ONE bs
    else
      -hornerM (tanRedG (tfNf IP SH) stNf SH NP1 NP2 NP3 x *
          tanRedG (tfNf IP SH) stNf SH NP1 NP2 NP3 x) ONE bs /
        oddPolyM a as (tanRedG (tfNf IP SH) stNf SH NP1 NP2 NP3 x)

set_option maxRecDepth 8000 in
theorem tanRatNfCWIR_eval (R : RatParams) (x : Binary32) :
    (tanRatNfCWIR R).evalP (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) (.cons x .nil) =
      tanRatNfF (ExecFloat.Binary.ofNatBits R.wT) (ExecFloat.Binary.ofNatBits R.wIP)
        (ExecFloat.Binary.ofNatBits R.wSH) (ExecFloat.Binary.ofNatBits R.wP1)
        (ExecFloat.Binary.ofNatBits R.wP2) (ExecFloat.Binary.ofNatBits R.wP3)
        (ExecFloat.Binary.ofNatBits R.wONE) (ExecFloat.Binary.ofNatBits R.wa)
        (R.was.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))
        (R.wbs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))) x := by
  simp only [tanRatNfCWIR, Exp.evalP, Env.get, oddPolyMIR_eval, hornerMIR_eval, tanRatNfF,
    tanRedG, tfNf, stNf, decide_eq_true_eq, tan_and_one]
  by_cases h1 : ExecFloat.Binary.abs x <
      (ExecFloat.Binary.ofNatBits R.wT : Binary32)
  · simp only [h1, ite_true]
  · by_cases h2 : ExecFloat.Binary.toNatBits (x *
        (ExecFloat.Binary.ofNatBits R.wIP : Binary32) +
          (ExecFloat.Binary.ofNatBits R.wSH : Binary32)) % 2 = 0
    · simp only [h1, h2, ite_true, ite_false]
    · simp only [h1, h2, ite_false]

/-! ## The kernel -/

/-- `n ≈ r·P(S)` and `d ≈ Q(S)` within relative `e1`, `e2`: `ratKer_spec` without FMA. -/
theorem ratKerNf_spec (a : Binary32) (as : List Binary32) (ONE : Binary32) (bs : List Binary32)
    (ha : Fin32 a) (has : ∀ c ∈ as, Fin32 c) (hONE : Fin32 ONE) (hONEv : val ONE = 1)
    (hbs : ∀ c ∈ bs, Fin32 c) {B rlo e1 e2 : ℝ} (hB4 : B ≤ 4) (hrlo : 0 < rlo)
    (hsafe : ∀ S ∈ Set.Icc 0 (B ^ 2),
      mkSafe (val a) (as.map val) S ∧ hornerMSafe S (kEs S) 1 (bs.map val))
    (hpos : ∀ S ∈ Set.Icc 0 (B ^ 2),
      0 < 1 + S * hornerR S (val a) (as.map val) ∧ 0 < hornerR S 1 (bs.map val))
    (hN : ∀ S ∈ Set.Icc 0 (B ^ 2),
      mkA (val a) (as.map val) S + mkB (val a) (as.map val) S / rlo ≤
        e1 * (1 + S * hornerR S (val a) (as.map val)))
    (hD : ∀ S ∈ Set.Icc 0 (B ^ 2),
      hornerME S (kEs S) 1 (bs.map val) ≤ e2 * hornerR S 1 (bs.map val))
    (r : Binary32) (hr : Fin32 r) (hlo : rlo ≤ |val r|) (hhi : |val r| ≤ B) :
    Fin32 (oddPolyM a as r) ∧ Fin32 (hornerM (r * r) ONE bs) ∧
      |val (oddPolyM a as r) - val r * (1 + val r ^ 2 * hornerR (val r ^ 2) (val a) (as.map val))|
        ≤ e1 * |val r * (1 + val r ^ 2 * hornerR (val r ^ 2) (val a) (as.map val))| ∧
      |val (hornerM (r * r) ONE bs) - hornerR (val r ^ 2) 1 (bs.map val)| ≤
        e2 * |hornerR (val r ^ 2) 1 (bs.map val)| := by
  have hS : val r ^ 2 ∈ Set.Icc 0 (B ^ 2) :=
    ⟨sq_nonneg _, by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hhi 2⟩
  obtain ⟨hks, hhs⟩ := hsafe _ hS
  obtain ⟨hP0, hQ0⟩ := hpos _ hS
  have hr4 : |val r| ≤ 4 := hhi.trans hB4
  obtain ⟨hnf, hne⟩ := oddPolyM_spec a as ha has r hr hr4 hks
  -- `s = fl(r·r)`
  have hsf : Fin32 (r * r) := mul_fin hr hr (by
    rw [abs_mul, two_127]
    have := mul_le_mul hr4 hr4 (abs_nonneg _) (by norm_num)
    linarith only [this, show (4 : ℝ) * 4 ≤ 2 ^ 127 by norm_num])
  have hse : |val (r * r) - val r ^ 2| ≤ kEs (val r ^ 2) := by
    have := mul_err hsf
    rw [show val r * val r = val r ^ 2 by ring, abs_of_nonneg (sq_nonneg (val r))] at this
    unfold kEs; exact this
  obtain ⟨hdf, hde⟩ := hornerM_spec (r * r) (val r ^ 2) (kEs (val r ^ 2)) hsf hse ONE bs hONE hbs
    (by rw [hONEv]; exact hhs)
  rw [hONEv] at hde
  refine ⟨hnf, hdf, ?_, ?_⟩
  · have e : oddPolyR (val a) (as.map val) (val r) =
        val r * (1 + val r ^ 2 * hornerR (val r ^ 2) (val a) (as.map val)) := by
      unfold oddPolyR; ring
    rw [abs_mul, abs_of_pos hP0, ← e]
    refine hne.trans ?_
    have hn := hN _ hS
    have hB0 : 0 ≤ mkB (val a) (as.map val) (val r ^ 2) := by
      have := hornerME_nonneg (val r ^ 2) (kEs (val r ^ 2)) (by unfold kEs; positivity) (val a)
        (as.map val)
      have : (0 : ℝ) ≤ η := by positivity
      have : (0 : ℝ) ≤ u := by positivity
      unfold mkB mβ mE
      positivity
    have hkb : mkB (val a) (as.map val) (val r ^ 2) ≤
        |val r| * (mkB (val a) (as.map val) (val r ^ 2) / rlo) := by
      rw [mul_div_assoc', le_div_iff₀ hrlo, mul_comm (|val r|)]
      exact mul_le_mul_of_nonneg_left hlo hB0
    calc _ ≤ |val r| * mkA (val a) (as.map val) (val r ^ 2) +
          |val r| * (mkB (val a) (as.map val) (val r ^ 2) / rlo) := by linarith only [hkb]
      _ = |val r| * (mkA (val a) (as.map val) (val r ^ 2) +
          mkB (val a) (as.map val) (val r ^ 2) / rlo) := by ring
      _ ≤ |val r| * (e1 * (1 + val r ^ 2 * hornerR (val r ^ 2) (val a) (as.map val))) :=
          mul_le_mul_of_nonneg_left hn (abs_nonneg _)
      _ = _ := by ring
  · rw [abs_of_pos hQ0]; exact hde.trans (hD _ hS)

/-! ## The Cody–Waite path -/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **The Cody–Waite path without FMA is within `2^3` ulp of `tan`** below `M`: `tanRatF_spec`,
the constants `p1`, `p2`, `p3` short enough for the products `kf·p` to be exact (`hex`), the
quotient within `κ` more. -/
theorem tanRatNfF_spec
    {T IP SH NP1 NP2 NP3 ONE a : Binary32} {as bs : List Binary32}
    {tT ip p1 p2 p3 M B0 B rlo τ2 τ εred ea tc ts Lm Cm G ε0 e1 e2 κ : ℝ} {m1 Kmax : ℤ}
    (hTf : Fin32 T) (hIPf : Fin32 IP) (hSHf : Fin32 SH) (hP1f : Fin32 NP1) (hP2f : Fin32 NP2)
    (hP3f : Fin32 NP3) (hONEf : Fin32 ONE) (haf : Fin32 a) (has : ∀ c ∈ as, Fin32 c)
    (hbs : ∀ c ∈ bs, Fin32 c)
    (hT : val T = tT) (hIP : val IP = ip) (hSH : val SH = 12582912)
    (hP1 : val NP1 = -p1) (hP2 : val NP2 = -p2) (hP3 : val NP3 = -p3)
    (hm1 : p1 = m1 * 2 ^ (-23 : ℤ))
    (hex : ∀ b : Binary32, (b = NP1 ∨ b = NP2 ∨ b = NP3) → ∃ m g : ℤ, val b = m * 2 ^ g ∧
      Kmax * |m| < 2 ^ 24 ∧ -149 ≤ g ∧ g ≤ 100)
    (hONE : val ONE = 1)
    (hT12 : tT = 1 / 4096) (hM20 : M < 2 ^ 20)
    (hMip : M * |ip| ≤ 2097150) (hκ0 : 0 ≤ κ) (hκ2 : κ < 1 / 2) (hκ : u * (M * |ip|) + η ≤ κ)
    (hip1 : |ip| ≤ 1 - 2 * κ) (hKmax : M * |ip| + (1 / 2 + κ) ≤ Kmax)
    (hB0 : Real.pi / 2 * (1 / 2 + κ + M * |2 / Real.pi - ip|) ≤ B0)
    (h1 : B0 + Kmax * |Real.pi / 2 - p1| < 1)
    (hτ2 : |Real.pi / 2 - p1 - p2| ≤ τ2) (hKτ2 : Kmax * τ2 ≤ 1)
    (hτ : |Real.pi / 2 - p1 - p2 - p3| ≤ τ) (hKτ : Kmax * τ ≤ 1)
    (hεred : u * (2 + u) + ((1 + u) * (u * Kmax * τ2 + Kmax * τ + η) + η) / (1 / 2 ^ 31) ≤ εred)
    (hεred1 : εred < 1)
    (hrlo0 : 0 < rlo) (hrlo : rlo ≤ 1 / 2 ^ 31 * (1 - εred)) (hB : B0 * (1 + εred) ≤ B)
    (hB1 : B ≤ 1)
    (hsafe : ∀ S ∈ Set.Icc 0 (B ^ 2),
      mkSafe (val a) (as.map val) S ∧ hornerMSafe S (kEs S) 1 (bs.map val))
    (hpos : ∀ S ∈ Set.Icc 0 (B ^ 2),
      0 < 1 + S * hornerR S (val a) (as.map val) ∧ 0 < hornerR S 1 (bs.map val))
    (hN : ∀ S ∈ Set.Icc 0 (B ^ 2),
      mkA (val a) (as.map val) S + mkB (val a) (as.map val) S / rlo ≤
        e1 * (1 + S * hornerR S (val a) (as.map val)))
    (hD : ∀ S ∈ Set.Icc 0 (B ^ 2),
      hornerME S (kEs S) 1 (bs.map val) ≤ e2 * hornerR S 1 (bs.map val))
    (htc : B ^ 13 / 87178291200 ≤ tc) (hts : B ^ 13 / 87178291200 ≤ ts)
    (happ : ∀ S ∈ Set.Icc 0 (B ^ 2),
      |(1 + S * hornerR S (val a) (as.map val)) * cosT S - hornerR S 1 (bs.map val) * sinT S| +
        |1 + S * hornerR S (val a) (as.map val)| * tc + |hornerR S 1 (bs.map val)| * ts ≤
        ea * hornerR S 1 (bs.map val) * sinL S)
    (hea : 0 ≤ ea) (hea1 : ea < 1)
    (hLm : 0 < Lm) (hL : ∀ t ∈ Set.Icc 0 (B ^ 2), Lm ≤ sinL t) (hCm : 0 < Cm)
    (hC : Cm ≤ 1 - B ^ 2 / 2)
    (hG : εred / ((1 - εred) * Lm * Cm) ≤ G) (hε0 : ea / (1 - ea) * (1 + G) + G ≤ ε0)
    (he10 : 0 ≤ e1) (he1 : e1 ≤ 1 / 2 ^ 20) (he20 : 0 ≤ e2) (he2 : e2 ≤ 1 / 2 ^ 20)
    (hE : u * (1 + ((e1 + e2 + 1 / 2 ^ 38) * (1 + ε0) + ε0)) +
      ((e1 + e2 + 1 / 2 ^ 38) * (1 + ε0) + ε0) + 1 / 2 ^ 60 ≤ 1 / 2 ^ 21)
    (x : Binary32) (hx : Fin32 x) (hM : |val x| ≤ M) :
    Fin32 (tanRatNfF T IP SH NP1 NP2 NP3 ONE a as bs x) ∧
      |val (tanRatNfF T IP SH NP1 NP2 NP3 ONE a as bs x) - Real.tan (val x)| ≤
        2 ^ (3 : ℤ) * ulp (Real.tan (val x)) := by
  unfold tanRatNfF
  by_cases htin : ExecFloat.Binary.abs x < T
  · simp only [htin, ite_true]
    refine ⟨hx, tan_tiny_close hx ?_⟩
    have := (lt_iff (abs_fin hx) hTf).1 htin
    rw [val_abs hx, hT, hT12] at this
    exact this
  simp only [htin, ite_false]
  have hge : tT ≤ |val x| := by
    rw [← hT, ← val_abs hx]
    exact not_lt.1 (fun h => htin ((lt_iff (abs_fin hx) hTf).2 h))
  rw [hT12] at hge
  have hu0 : (0 : ℝ) ≤ u := by unfold u; positivity
  have hη0 : (0 : ℝ) ≤ η := by unfold η; positivity
  have hεred0 : 0 ≤ εred := by
    have hτ0 := (abs_nonneg _).trans hτ
    have hτ20 := (abs_nonneg _).trans hτ2
    have hK0 : (0 : ℝ) ≤ Kmax := by
      have := mul_nonneg ((abs_nonneg (val x)).trans hM) (abs_nonneg ip)
      linarith only [hKmax, this, hκ0]
    have a1 := mul_nonneg (mul_nonneg hu0 hK0) hτ20
    have a2 := mul_nonneg hK0 hτ0
    have a3 : 0 ≤ u * Kmax * τ2 + Kmax * τ + η := by linarith only [hη0, a1, a2]
    have a4 := mul_nonneg (by linarith only [hu0] : (0 : ℝ) ≤ 1 + u) a3
    have hc : 0 ≤ (1 + u) * (u * Kmax * τ2 + Kmax * τ + η) + η := by linarith only [hη0, a4]
    have h6 := div_nonneg hc (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 31)
    have h7 := mul_nonneg hu0 (by linarith only [hu0] : (0 : ℝ) ≤ 2 + u)
    linarith
  -- the reduction
  have htf : ∀ y : Binary32, Fin32 y → |val y| ≤ M → Fin32 (tfNf IP SH y) ∧
      ∃ n : ℤ, val (tfNf IP SH y) = n ∧
        |(n : ℝ) - (val y * ip + 12582912)| ≤ 1 / 2 + κ ∧ 8388608 ≤ n ∧ n < 16777216 := by
    intro y hy hyM
    have hM0 : 0 ≤ M := (abs_nonneg _).trans hyM
    have hsm : |val y * val IP| ≤ 2097150 := by
      rw [abs_mul, hIP]; exact (mul_le_mul_of_nonneg_right hyM (abs_nonneg _)).trans hMip
    obtain ⟨h1', n, h2, h3, h4, h5⟩ := shift_round_add hy hIPf hSHf hSH hsm
    refine ⟨h1', n, h2, ?_, h4, h5⟩
    have hu1 : u * |val y * val IP| ≤ u * (M * |ip|) := by
      rw [abs_mul, hIP]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hyM (abs_nonneg _)) hu0
    rw [hIP] at h3 hu1
    exact h3.trans (add_le_add le_rfl ((add_le_add hu1 le_rfl).trans hκ))
  have hst : ∀ (k : ℤ) (kf b c : Binary32), val kf = k → |k| ≤ Kmax →
      (b = NP1 ∨ b = NP2 ∨ b = NP3) → Fin32 kf → Fin32 b → Fin32 c →
      |val kf * val b + val c| ≤ 2 ^ (127 : ℤ) →
      Fin32 (stNf kf b c) ∧ val (stNf kf b c) = Model.roundAt fmt (val kf * val b + val c) := by
    intro k kf b c hkf hk hb hkff hbf hcf hr
    obtain ⟨m, g, hv, hmk, hg, hg'⟩ := hex b hb
    refine stNf_spec hkff hbf hcf (n := k * m) (e := g) ?_ ?_ hg hg' hr
    · rw [hkf, hv]; push_cast; ring
    · rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hk (abs_nonneg _)) hmk
  obtain ⟨hrf, k, hpar, hδρ, hρB0, hred⟩ := tanRedG_spec hSHf hP1f hP2f hP3f hSH hκ0 hκ2 htf hst
    hP1 hP2 hP3 hm1 (tan_pi_dist hM20) hip1 hKmax hB0 h1 hτ2 hKτ2 hτ hKτ (by norm_num) hεred
    x hx hM (le_trans (by norm_num) hge)
  have hker := fun r hr hlo hhi => ratKerNf_spec a as ONE bs haf has hONEf hONE hbs
    (hB1.trans (by norm_num)) hrlo0 hsafe hpos hN hD r hr hlo hhi
  exact tanQuot_spec (N := oddPolyM a as) (D := fun r => hornerM (r * r) ONE bs)
    (A := val a) (As := as.map val) (Bs := bs.map val) hM20 hεred0 hεred1 hrlo0 hrlo hB hB1 hker
    hpos htc hts happ hea hea1 hLm hL hCm hC hG hε0 he10 he1 he20 he2 hE x hx hM hge
    (ExecFloat.Binary.toNatBits (tfNf IP SH x)) k hpar _ hrf hδρ hρB0 hred

/-- `ratPi_checks` with the quotient off by up to `κ` more. -/
theorem ratPiNf_checks {lo hi ip p1 p2 p3 M B0 Kmax τ2 τ κ : ℚ} (hlo : (lo : ℝ) < Real.pi)
    (hhi : Real.pi < hi) (h0 : 0 < lo) (hM0 : 0 ≤ M) (hK0 : 0 ≤ Kmax) (hκ0 : 0 ≤ κ)
    (c1 : hi / 2 * (1 / 2 + κ + M * absDist (2 / hi) (2 / lo) ip) ≤ B0)
    (c2 : B0 + Kmax * absDist (lo / 2) (hi / 2) p1 < 1)
    (c3 : absDist (lo / 2) (hi / 2) (p1 + p2) ≤ τ2)
    (c4 : absDist (lo / 2) (hi / 2) (p1 + p2 + p3) ≤ τ) :
    Real.pi / 2 * (1 / 2 + (κ : ℝ) + M * |2 / Real.pi - ip|) ≤ B0 ∧
      (B0 : ℝ) + Kmax * |Real.pi / 2 - p1| < 1 ∧ |Real.pi / 2 - p1 - p2| ≤ τ2 ∧
      |Real.pi / 2 - p1 - p2 - p3| ≤ τ := by
  have hpi0 := Real.pi_pos
  have h2a : ((2 / hi : ℚ) : ℝ) < 2 / Real.pi := by
    push_cast; exact div_lt_div_of_pos_left (by norm_num) hpi0 hhi
  have h2b : 2 / Real.pi < ((2 / lo : ℚ) : ℝ) := by
    push_cast
    exact div_lt_div_of_pos_left (by norm_num) (by exact_mod_cast h0) hlo
  have d1 := abs_sub_le_absDist ip h2a h2b
  have hB : (0 : ℚ) ≤ 1 / 2 + M * absDist (2 / hi) (2 / lo) ip + κ := by
    have h : (0 : ℝ) ≤ absDist (2 / hi) (2 / lo) ip := (abs_nonneg _).trans d1
    have : (0 : ℚ) ≤ absDist (2 / hi) (2 / lo) ip := by exact_mod_cast h
    have := mul_nonneg hM0 this
    linarith only [this, hκ0]
  -- the other three facts are those of `ratPi_checks` with `B0 - κ·hi/2`
  have hhi0 : (0 : ℚ) ≤ hi / 2 := by
    have h : (0 : ℝ) ≤ hi := (hpi0.trans hhi).le
    have : (0 : ℚ) ≤ hi := by exact_mod_cast h
    linarith only [this]
  have hB00 : (0 : ℚ) ≤ B0 := le_trans (mul_nonneg hhi0 (by linarith only [hB])) c1
  obtain ⟨-, k2, k3, k4⟩ := ratPi_checks (M := M) (ip := ip) (p1 := p1) (p2 := p2) (p3 := p3)
    (B0 := B0) (Kmax := Kmax) (τ2 := τ2) (τ := τ) hlo hhi h0 hM0 hK0
    (le_trans (mul_le_mul_of_nonneg_left (by linarith only [hκ0]) hhi0) c1) c2 c3 c4
  refine ⟨?_, k2, k3, k4⟩
  have h := (Rat.cast_le (K := ℝ)).2 c1
  push_cast at h
  have hM0r : (0 : ℝ) ≤ M := by exact_mod_cast hM0
  have hκ0r : (0 : ℝ) ≤ κ := by exact_mod_cast hκ0
  have hin : (0 : ℝ) ≤ 1 / 2 + κ + M * |2 / Real.pi - ip| := by
    have := mul_nonneg hM0r (abs_nonneg (2 / Real.pi - (ip : ℝ)))
    linarith only [this, hκ0r]
  calc Real.pi / 2 * (1 / 2 + (κ : ℝ) + M * |2 / Real.pi - ip|)
      ≤ (hi : ℝ) / 2 * (1 / 2 + κ + M * absDist (2 / hi) (2 / lo) ip) := by
        apply mul_le_mul (by linarith only [hhi]) _ hin (by linarith only [hpi0, hhi])
        have := mul_le_mul_of_nonneg_left d1 hM0r; linarith only [this]
    _ ≤ B0 := h

/-! ## The whole program -/

/-- The rational path below `M`, `slow` elsewhere. -/
def tanRatNfFn (R : RatParams) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, cutIR (tanRatNfCWIR R) slow R.wM⟩

/-- **The FMA-free rational `tanf` keeps the promise of `mathri_tanf_p3`**, from the path below
`M` and a `slow` program of the same promise. -/
theorem tanRatNf_spec (R : RatParams) (slow : CertifiedTanFull) (hp : slow.p ≤ 3) (name : String)
    {Mr : ℝ} {Mr' : ℚ}
    (hw1 : 2 ^ 23 ≤ R.wM) (hw2 : R.wM < 0x7f800000) (hMr : wordAbs32 R.wM = Mr)
    (hdM : decodes R.wM Mr' = true) (hMr' : (Mr' : ℝ) = Mr)
    (hT0 : 0 < val (ExecFloat.Binary.ofNatBits R.wT : Binary32))
    (hTf : Fin32 (ExecFloat.Binary.ofNatBits R.wT : Binary32))
    (hCW : ∀ x : Binary32, Fin32 x → |val x| ≤ Mr →
      Fin32 (tanRatNfF (ExecFloat.Binary.ofNatBits R.wT) (ExecFloat.Binary.ofNatBits R.wIP)
          (ExecFloat.Binary.ofNatBits R.wSH) (ExecFloat.Binary.ofNatBits R.wP1)
          (ExecFloat.Binary.ofNatBits R.wP2) (ExecFloat.Binary.ofNatBits R.wP3)
          (ExecFloat.Binary.ofNatBits R.wONE) (ExecFloat.Binary.ofNatBits R.wa)
          (R.was.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))
          (R.wbs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))) x) ∧
      |val (tanRatNfF (ExecFloat.Binary.ofNatBits R.wT) (ExecFloat.Binary.ofNatBits R.wIP)
          (ExecFloat.Binary.ofNatBits R.wSH) (ExecFloat.Binary.ofNatBits R.wP1)
          (ExecFloat.Binary.ofNatBits R.wP2) (ExecFloat.Binary.ofNatBits R.wP3)
          (ExecFloat.Binary.ofNatBits R.wONE) (ExecFloat.Binary.ofNatBits R.wa)
          (R.was.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)))
          (R.wbs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))) x) -
        Real.tan (val x)| ≤ 2 ^ (3 : ℤ) * ulp (Real.tan (val x))) :
    TanSpecFull (tanRatNfFn R slow.fn.body name).run 3 := by
  have hMw : wordAbs32 R.wM = (Mr' : ℝ) := by rw [hMr, hMr']
  obtain ⟨hfin, hnf⟩ := cut_run (tanRatNfCWIR R) slow.fn.body R.wM name name slow.fn.name hdM
    hw1 hw2 hMw
  have hslow : (⟨slow.fn.name, slow.fn.body⟩ : Fn1).run = slow.fn.run := rfl
  have hfast : ∀ x : Binary32, (⟨name, tanRatNfCWIR R⟩ : Fn1).run x = _ :=
    fun x => tanRatNfCWIR_eval R x
  have hM0 : (0 : ℝ) < Mr := by
    rw [← hMr]
    exact lt_of_lt_of_le (zpow_pos (by norm_num : (0 : ℝ) < 2) _) (wordAbs32_bounds R.wM).1
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [show (tanRatNfFn R slow.fn.body name).run x = _ from hfin x hx]
    split_ifs with h
    · rw [hfast x]; exact hCW x hx (by rw [← hMr']; exact h.le)
    · rw [hslow]; exact F32.close_mono (slow.sound.1 x hx) hp
  · intro x hx
    rw [show (tanRatNfFn R slow.fn.body name).run x = _ from hnf x hx, hslow]
    exact slow.sound.2.1 x hx
  · intro x hx h0
    rw [show (tanRatNfFn R slow.fn.body name).run x = _ from hfin x hx,
      ite_eq_left (by rw [h0, abs_zero, hMr']; exact hM0), hfast x]
    unfold tanRatNfF
    have hT : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits R.wT : Binary32) := by
      rw [lt_iff (abs_fin hx) hTf, val_abs hx, h0, abs_zero]; exact hT0
    simp only [hT, ite_true]

end Mathri.Tan
