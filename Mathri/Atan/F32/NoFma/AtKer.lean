/-
The kernel of the FMA-free binary32 `atan` programs, in binary64 with no FMA, around a polynomial
evaluation `pe` of `P` on `[0, 1]`. With `a = |x|` (exact in binary64):

    q = a  (a ≤ 1),   q = RN(1/a)  (a > 1)        both computed, selected
    s = RN(q·q),   t = RN(q + RN(RN(q·s)·pe(s)))   ≈ arctan q
    K = t  (a ≤ 1),   K = RN(π/2 - t)  (a > 1)

`arctan a = π/2 - arctan(1/a)` above `1`. The division and both results are computed and selected
(`?:` in C), so the kernel has no branch.

`atNK_spec`: with `pe` within `EP` of `P`, `|P| ≤ MP`, `v ↦ v·P(v)` `L`-Lipschitz and
`|arctan q - (q + q³·P(q²))| ≤ ε·q` on `[0, 1]` (`AtPolyOK`), the kernel is within `c·arctan a` of
`arctan a` for `a ≥ 2^-12`, `c = 3/2·(ε + C + L/2^53 + 2^-58) + 2^-49`, `C` the bound of
`Mathri.Atan.nf_t`: below `1` the error is relative to `q = a ≤ 3/2·arctan a`
(`Mathri.Atan.arctan_ge`), above it within `ε + C + …` of `π/2 - arctan(1/a) ≥ π/4`.
-/
module

public import Mathri.Atan.F32.NoFma.Eval
public import Mathri.Atan.F32.NoFma.AtApprox
public import Mathri.Atan.F32.Arc
public import Mathri.F32.Word
import Mathri.F32.Cmp
import Mathri.F32.Bits
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.Real.Atan
import Mathri.Real.Atan2
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Sinh
open Mathri.F32 (ofW wordOf)

set_option exponentiation.threshold 2000

/-- What the kernel needs of a polynomial evaluation `pe` of `hb l` on `[0, 1]`. -/
structure AtPolyOK (pe : Binary64 → Binary64) (l : List ℚ) (EP MP L ε : ℝ) : Prop where
  eval : ∀ {s : Binary64}, Fin64 s → 0 ≤ val s → val s ≤ 1 →
    Fin64 (pe s) ∧ |val (pe s) - hb l (val s)| ≤ EP
  bound : ∀ {v : ℝ}, 0 ≤ v → v ≤ 1 → |hb l v| ≤ MP
  lip : ∀ {v v' : ℝ}, 0 ≤ v → v ≤ 1 → 0 ≤ v' → v' ≤ 1 →
    |v * hb l v - v' * hb l v'| ≤ L * |v - v'|
  approx : ∀ {q : ℝ}, 0 ≤ q → q ≤ 1 → |Real.arctan q - (q + q ^ 3 * hb l (q ^ 2))| ≤ ε * q

/-! ## The model and the program -/

/-- At most `1`: the magnitude word `ax` is at most that of `1`. -/
def atLo (ax : BitVec 32) : Bool := decide (ax.toNat < (0x3f800001#32).toNat)

/-- `t ≈ arctan q`. -/
def atNT (pe : Binary64 → Binary64) (q : Binary64) : Binary64 := q + q * (q * q) * pe (q * q)

/-- **The kernel** `|atan|` on the magnitude word `ax`. -/
def atNK (pe : Binary64 → Binary64) (ax : BitVec 32) : Binary64 :=
  let q := if atLo ax = true then ofW ax else d64 wOne64 / ofW ax
  if atLo ax = true then atNT pe q else f64w wPI2 - atNT pe q

/-- The kernel around the polynomial `pIR`, on `[ax, …]`. -/
def atNKIR (pIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64) {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  -- [a, ax]
  .note (.rem "|atan| without FMA: q = a for a <= 1, else 1/a, and atan(a) = pi/2 -
      atan(1/a).
      Both are computed and selected, so there is no branch.") <|
  .let_ "a" (.ext (.ofBits (v# 0)))
  -- [lo, a, ax]
  (.let_ "lo" (.expect (.ult (v# 1) (.word 0x3f800001#32)) true)
  -- [ia, lo, a, ax]
  (.let_ "ia" (.div64 (.f64 wOne64) (v# 1))
  -- [q, ia, lo, a, ax]
  (.let_ "q" (.ite (v# 1) (v# 2) (v# 0))
  -- [s, q, …]
  (.note (.rem "\natan(q) = t = q + q^3 * P(q^2).") <|
   .let_ "s" (.mul64 (v# 0) (v# 0))
  -- [p, s, q, …]
  (.let_ "p" (.let_ "s" (v# 0) pIR)
  -- [t, p, s, q, ia, lo, a, ax]
  (.let_ "t" (.add64 (v# 2) (.mul64 (.mul64 (v# 2) (v# 1)) (v# 0)))
  -- [th, t, p, s, q, ia, lo, a, ax]
  (.note (.rem "pi/2 - t for a > 1.") <|
   .let_ "co" (.sub64 (.f64 wPI2) (v# 0))
  (.ite (v# 6) (v# 1) (v# 0)))))))))

set_option maxRecDepth 20000 in
theorem atNKIR_eval (pool : Nat → Binary32) {pIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64}
    {pe : Binary64 → Binary64}
    (hp : ∀ {Γ : List Ty} (s : Binary64) (ρ : Env Γ), pIR.evalP pool (.cons s ρ) = pe s)
    {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (atNKIR pIR).evalP pool (.cons ax ρ) = atNK pe ax := by
  simp only [atNKIR, Exp.evalP, Env.get, hp]
  unfold atNK atNT atLo ofW
  cases decide (ax.toNat < (0x3f800001#32).toNat) <;> rfl

/-! ## Rounding to nearest between `0` and `1` -/

/-- A real in `[0, 1]` rounds into `[0, 1]`. -/
theorem rn_unit {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    0 ≤ Model.roundAt fmt z ∧ Model.roundAt fmt z ≤ 1 := by
  have k0 := round_nearest onGrid_zero z
  have k1 := round_nearest onGrid_one z
  rw [zero_sub, abs_neg, abs_of_nonneg h0] at k0
  rw [abs_of_nonneg (a := 1 - z) (by linarith only [h1])] at k1
  constructor
  · have := (abs_le.1 k0).1; linarith only [this]
  · have := (abs_le.1 k1).2; linarith only [this]

/-! ## The error -/

/-- `t` against `arctan q`, for `0 ≤ q ≤ 1`: within `(ε + C + L/2^53)·q + 2^-189`. -/
theorem atNT_abs {pe : Binary64 → Binary64} {l : List ℚ} {EP MP L ε C : ℝ}
    (h : AtPolyOK pe l EP MP L ε) (hMP : MP + EP ≤ 1) (hL0 : 0 ≤ L) (hL : L ≤ 2 ^ 9)
    (hC : ((1 * (MP + EP) / 2 ^ 53 + 1 * EP) * (1 + 1 / 2 ^ 53) + 1 * MP / 2 ^ 53) *
        (1 + 1 / 2 ^ 53) + (1 + 1 * MP) / 2 ^ 53 ≤ C)
    {q : Binary64} (fq : Fin64 q) (hq0' : 0 ≤ val q) (hq1 : val q ≤ 1) :
    Fin64 (atNT pe q) ∧
      |val (atNT pe q) - Real.arctan (val q)| ≤ (ε + C + L / 2 ^ 53) * val q + 1 / 2 ^ 189 := by
  have bq : |val q| ≤ 1 := by rw [abs_of_nonneg hq0']; exact hq1
  obtain ⟨fs, es, -⟩ := rn_mul fq fq bq bq (by norm_num)
  have es' := weaken_η es
  have hqq : 0 ≤ val q * val q := mul_nonneg hq0' hq0'
  have hqq1 : val q * val q ≤ 1 := (mul_le_mul_of_nonneg_left hq1 hq0').trans (by rw [mul_one]; exact hq1)
  obtain ⟨hs0, hs1⟩ := rn_unit hqq hqq1
  rw [← mul_val fs] at hs0 hs1
  obtain ⟨fp, ep⟩ := h.eval fs hs0 hs1
  have hP := h.bound hs0 hs1
  obtain ⟨ft, et⟩ := nf_t fq fs fp hq0' hq1 hs0 hs1 le_rfl ep hP hMP hC
  refine ⟨ft, ?_⟩
  have ha := h.approx hq0' hq1
  rw [abs_of_nonneg hqq] at es'
  have hl := h.lip hs0 hs1 (sq_nonneg (val q)) (by rw [sq]; exact hqq1)
  set s := val (q * q)
  set P := hb l s
  -- `q·s·P(s)` against `q·q²·P(q²)`
  have hk : |val q * s * P - val q ^ 3 * hb l (val q ^ 2)| ≤
      val q * (L * (1 / 9007199254740992 * (val q * val q) + 1 / 2 ^ 200)) := by
    rw [show val q * s * P - val q ^ 3 * hb l (val q ^ 2) =
      val q * (s * P - val q ^ 2 * hb l (val q ^ 2)) by ring, abs_mul, abs_of_nonneg hq0']
    refine mul_le_mul_of_nonneg_left (hl.trans ?_) hq0'
    rw [sq]; exact mul_le_mul_of_nonneg_left es' hL0
  have tri : |val (atNT pe q) - Real.arctan (val q)| ≤
      |val (atNT pe q) - (val q + val q * s * P)| + |val q * s * P - val q ^ 3 * hb l (val q ^ 2)| +
        |Real.arctan (val q) - (val q + val q ^ 3 * hb l (val q ^ 2))| := by
    have e : val (atNT pe q) - Real.arctan (val q) =
        (val (atNT pe q) - (val q + val q * s * P)) + (val q * s * P - val q ^ 3 * hb l (val q ^ 2)) -
          (Real.arctan (val q) - (val q + val q ^ 3 * hb l (val q ^ 2))) := by ring
    rw [e]
    have t1 := abs_sub ((val (atNT pe q) - (val q + val q * s * P)) +
      (val q * s * P - val q ^ 3 * hb l (val q ^ 2)))
      (Real.arctan (val q) - (val q + val q ^ 3 * hb l (val q ^ 2)))
    have t2 := abs_add_le (val (atNT pe q) - (val q + val q * s * P))
      (val q * s * P - val q ^ 3 * hb l (val q ^ 2))
    linarith only [t1, t2]
  have k1 : val q * (L * (1 / 9007199254740992 * (val q * val q))) ≤ val q * (L / 2 ^ 53) := by
    refine mul_le_mul_of_nonneg_left ?_ hq0'
    have := mul_le_mul_of_nonneg_left hqq1 hL0
    linarith only [this]
  have k2 : val q * (L * (1 / 2 ^ 200)) ≤ 1 / 2 ^ 191 := by
    have := mul_le_mul hq1 hL hL0 zero_le_one; linarith only [this]
  have e1 : val (atNT pe q) = val (q + q * (q * q) * pe (q * q)) := rfl
  rw [e1] at tri ⊢
  linarith only [tri, et, hk, ha, k1, k2]

/-- `t` against `arctan q`, for `2^-130 ≤ q ≤ 1`. -/
private theorem atNT_err {pe : Binary64 → Binary64} {l : List ℚ} {EP MP L ε C : ℝ}
    (h : AtPolyOK pe l EP MP L ε) (hMP : MP + EP ≤ 1) (hL0 : 0 ≤ L) (hL : L ≤ 2 ^ 9)
    (hC : ((1 * (MP + EP) / 2 ^ 53 + 1 * EP) * (1 + 1 / 2 ^ 53) + 1 * MP / 2 ^ 53) *
        (1 + 1 / 2 ^ 53) + (1 + 1 * MP) / 2 ^ 53 ≤ C)
    {q : Binary64} (fq : Fin64 q) (hq0 : 1 / 2 ^ 130 ≤ val q) (hq1 : val q ≤ 1) :
    Fin64 (atNT pe q) ∧
      |val (atNT pe q) - Real.arctan (val q)| ≤ (ε + C + L / 2 ^ 53 + 1 / 2 ^ 58) * val q := by
  obtain ⟨f, e⟩ := atNT_abs h hMP hL0 hL hC fq (le_trans (by norm_num) hq0) hq1
  refine ⟨f, e.trans ?_⟩
  have k3 : (1 : ℝ) / 2 ^ 189 ≤ 1 / 2 ^ 58 * val q := by linarith only [hq0]
  linarith only [k3]

/-- The word test: `ax` is at most that of `1`. -/
private theorem atLo_iff {x : Binary32} (hx : F32.Fin32 x) :
    atLo (wordOf x &&& 0x7fffffff#32) = true ↔ |F32.val x| ≤ 1 := by
  have hc1' : F32.wordAbs32 0x3f800000 = 1 := by norm_num [F32.wordAbs32]
  have hw := F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)
  rw [hc1'] at hw
  unfold atLo
  rw [decide_eq_true_iff, F32.ax_toNat x, show (0x3f800001#32).toNat = 0x3f800001 from rfl]
  constructor
  · intro k
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x3f800000 with k' | k'
    · exact (hw.1 k').le
    · exact (hw.2.1 (by omega)).le
  · intro k
    by_contra k'
    linarith only [hw.2.2 (by omega), k]

/-- Above `1`: `RN(π/2 - t(RN(1/a)))` within `B + 2^-50` of `arctan a`, `t` within `B·q` of
`arctan q`. -/
private theorem atNK_hi {pe : Binary64 → Binary64} {B : ℝ}
    (het : ∀ {q : Binary64}, Fin64 q → 1 / 2 ^ 130 ≤ val q → val q ≤ 1 →
      Fin64 (atNT pe q) ∧ |val (atNT pe q) - Real.arctan (val q)| ≤ B * val q)
    (hB0 : 0 ≤ B) (hB : B ≤ 1 / 6) {A : Binary64} (fa : Fin64 A) (h1 : 1 < val A)
    (ha2 : val A < 2 ^ 128) :
    Fin64 (f64w wPI2 - atNT pe (d64 wOne64 / A)) ∧
      |val (f64w wPI2 - atNT pe (d64 wOne64 / A)) - Real.arctan (val A)| ≤ B + 1 / 2 ^ 50 := by
  set a := val A
  obtain ⟨f1, v1⟩ := wOne64_spec
  obtain ⟨fq, eq, -⟩ := rn_div f1 fa (A := 1) (by rw [v1]; norm_num) (by linarith only [h1])
    (by norm_num)
  have eq' := weaken_η eq
  rw [v1] at eq'
  have hia0 : 0 < 1 / a := by
    have : 0 < a := by linarith only [h1]
    positivity
  have hia1 : 1 / a < 1 := by rw [div_lt_one (by linarith only [h1])]; exact h1
  rw [abs_of_pos hia0] at eq'
  have hq01 := rn_unit hia0.le hia1.le
  rw [← v1, ← div_val fa fq] at hq01
  set q := d64 wOne64 / A
  have hq0 : 1 / 2 ^ 130 ≤ val q := by
    have : 1 / 2 ^ 128 ≤ 1 / a := by
      rw [div_le_div_iff₀ (by positivity) (by linarith only [h1])]; linarith only [ha2]
    have k := (abs_le.1 eq').1
    linarith only [k, this, hia1]
  have hq1 : val q ≤ 1 := hq01.2.trans v1.le
  obtain ⟨ft, et⟩ := het fq hq0 hq1
  -- `arctan q` against `arctan (1/a)`
  have hd : |Real.arctan (val q) - Real.arctan (1 / a)| ≤ 1 / 9007199254740992 * (1 / a) +
      1 / 2 ^ 200 := by
    have hqa : 0 ≤ val q * (1 / a) := mul_nonneg hq01.1 hia0.le
    have k := Mathri.Real.abs_arctan_sub_le (a := val q) (b := 1 / a)
      (by linarith only [hqa])
    refine k.trans ?_
    rw [div_le_iff₀ (by linarith only [hqa])]
    have hE0 : 0 ≤ 1 / 9007199254740992 * (1 / a) + 1 / 2 ^ 200 :=
      add_nonneg (mul_nonneg (by norm_num) hia0.le) (by norm_num)
    have k2 := mul_le_mul_of_nonneg_left (by linarith only [hqa] : 1 ≤ 1 + val q * (1 / a)) hE0
    linarith only [eq', k2]
  -- the subtraction
  obtain ⟨fp, ep⟩ := wPI2_spec
  have hp4 := Real.pi_le_four
  have hp3 := Real.pi_gt_three
  have bp : |val (f64w wPI2)| ≤ 2 := by
    have := abs_le_of_sub ep
    rw [abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)] at this
    have := Real.pi_lt_d2
    linarith only [this, ‹|val (f64w wPI2)| ≤ Real.pi / 2 + Real.pi / 2 / 2 ^ 54›]
  have hTa : |val (atNT pe q) - Real.arctan (1 / a)| ≤ B + 1 / 2 ^ 52 := by
    have k1 : B * val q ≤ B := mul_le_of_le_one_right hB0 hq1
    have := abs_sub_le (val (atNT pe q)) (Real.arctan (val q)) (Real.arctan (1 / a))
    linarith only [this, et, hd, k1, hia1]
  have hia := Real.arctan_nonneg.2 hia0.le
  have hia' : Real.arctan (1 / a) ≤ 1 := by
    have := Mathri.Real.abs_arctan_le (1 / a)
    rw [abs_of_nonneg hia, abs_of_pos hia0] at this; linarith only [this, hia1]
  have bt : |val (atNT pe q)| ≤ 2 := by
    have := abs_le_of_sub hTa
    rw [abs_of_nonneg hia] at this
    linarith only [this, hia', hB]
  obtain ⟨fk, ek, -⟩ := rn_sub fp ft bp bt (by norm_num)
  have ek' := weaken_η ek
  refine ⟨fk, ?_⟩
  have hF : Real.arctan a = Real.pi / 2 - Real.arctan (1 / a) :=
    Mathri.Real.arctan_eq_pi_div_two_sub_inv (by linarith only [h1])
  have hF1 : Real.pi / 4 ≤ Real.arctan a := by
    rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone h1.le
  set t := val (atNT pe q)
  set K := val (f64w wPI2 - atNT pe q)
  set p2 := val (f64w wPI2)
  have hpt : |p2 - t| ≤ 4 := (abs_sub _ _).trans (by linarith only [bp, bt])
  have k3 : 1 / 9007199254740992 * |p2 - t| ≤ 1 / 9007199254740992 * 4 :=
    mul_le_mul_of_nonneg_left hpt (by norm_num)
  have ep' : |p2 - Real.pi / 2| ≤ 1 / 2 ^ 53 := ep.trans (by linarith only [hp4])
  -- `K - F = (K - (p2 - t)) + (p2 - π/2) - (t - arctan (1/a))`
  have tri : |K - Real.arctan a| ≤ |K - (p2 - t)| + |p2 - Real.pi / 2| +
      |t - Real.arctan (1 / a)| := by
    rw [hF, show K - (Real.pi / 2 - Real.arctan (1 / a)) =
      (K - (p2 - t)) + (p2 - Real.pi / 2) - (t - Real.arctan (1 / a)) by ring]
    have t1 := abs_sub ((K - (p2 - t)) + (p2 - Real.pi / 2)) (t - Real.arctan (1 / a))
    have t2 := abs_add_le (K - (p2 - t)) (p2 - Real.pi / 2)
    linarith only [t1, t2]
  have hK : |K - Real.arctan a| ≤ B + 1 / 2 ^ 50 := by
    linarith only [tri, ek', k3, ep', hTa]
  exact hK

/-- **The kernel**: within `c·arctan a` of `arctan a`, `a = |x| ≥ 2^-12`. -/
theorem atNK_spec {pe : Binary64 → Binary64} {l : List ℚ} {EP MP L ε C c : ℝ}
    (h : AtPolyOK pe l EP MP L ε) (hMP : MP + EP ≤ 1) (hL0 : 0 ≤ L) (hL : L ≤ 2 ^ 9)
    (hε : 0 ≤ ε)
    (hC : ((1 * (MP + EP) / 2 ^ 53 + 1 * EP) * (1 + 1 / 2 ^ 53) + 1 * MP / 2 ^ 53) *
        (1 + 1 / 2 ^ 53) + (1 + 1 * MP) / 2 ^ 53 ≤ C) (hC0 : 0 ≤ C)
    (hc : 3 / 2 * (ε + C + L / 2 ^ 53 + 1 / 2 ^ 58) + 1 / 2 ^ 49 ≤ c) (hc4 : c ≤ 1 / 4)
    {x : Binary32} (hx : F32.Fin32 x) (h12 : 1 / 2 ^ 12 ≤ |F32.val x|) :
    Fin64 (atNK pe (wordOf x &&& 0x7fffffff#32)) ∧
      |val (atNK pe (wordOf x &&& 0x7fffffff#32)) - Real.arctan (|F32.val x|)| ≤
        c * Real.arctan (|F32.val x|) := by
  obtain ⟨fa, va⟩ := ofW_spec hx
  have hlo := atLo_iff hx
  set ax := wordOf x &&& 0x7fffffff#32
  set a := |F32.val x|
  set B := ε + C + L / 2 ^ 53 + 1 / 2 ^ 58
  have hB0 : 0 ≤ B := by
    show 0 ≤ ε + C + L / 2 ^ 53 + 1 / 2 ^ 58
    have k1 : 0 ≤ L / 2 ^ 53 := div_nonneg hL0 (by norm_num)
    have k2 : (0 : ℝ) ≤ 1 / 2 ^ 58 := by norm_num
    linarith only [k1, k2, hε, hC0]
  have hc1 : 3 / 2 * B ≤ c := by linarith only [hc]
  have hA0 : 0 ≤ Real.arctan a := Real.arctan_nonneg.2 (abs_nonneg _)
  rcases le_or_gt a 1 with h1 | h1
  · -- `a ≤ 1`: `q = a`
    have e : atNK pe ax = atNT pe (ofW ax) := by
      unfold atNK; simp only [hlo.2 h1, ite_true]
    rw [e]
    obtain ⟨ft, et⟩ := atNT_err h hMP hL0 hL hC fa (by rw [va]; linarith only [h12])
      (by rw [va]; exact h1)
    rw [va] at et
    change _ ≤ B * a at et
    refine ⟨ft, et.trans ?_⟩
    have hg : 2 / 3 * a ≤ Real.arctan a := arctan_ge (abs_nonneg _) h1
    have k1 := mul_le_mul_of_nonneg_left hg hB0
    have k2 := mul_le_mul_of_nonneg_right hc1 hA0
    linarith only [k1, k2]
  · -- `a > 1`: `q = RN(1/a)`, `π/2 - t`
    have hl : atLo ax = false := by
      rcases h' : atLo ax
      · rfl
      · have := hlo.1 h'; linarith only [this, h1]
    have e : atNK pe ax = f64w wPI2 - atNT pe (d64 wOne64 / ofW ax) := by
      unfold atNK; simp only [hl, Bool.false_eq_true, ite_false]
    rw [e]
    have ha2 : a < 2 ^ 128 := by
      have := F32.abs_val_lt x hx
      rw [show (2 : ℝ) ^ (128 : ℤ) = 2 ^ 128 by norm_num] at this; exact this
    have hB : B ≤ 1 / 6 := by linarith only [hc1, hc4]
    obtain ⟨fk, hK⟩ := atNK_hi (fun fq hq0 hq1 => atNT_err h hMP hL0 hL hC fq hq0 hq1) hB0 hB fa
      (by rw [va]; exact h1) (by rw [va]; exact ha2)
    rw [va] at hK
    change _ ≤ B + 1 / 2 ^ 50 at hK
    refine ⟨fk, hK.trans ?_⟩
    have hF1 : Real.pi / 4 ≤ Real.arctan a := by
      rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone h1.le
    have hp3 := Real.pi_gt_three
    have k4 : 3 / 4 * (3 / 2 * B + 1 / 2 ^ 49) ≤ c * Real.arctan a := by
      have : 3 / 4 ≤ Real.arctan a := by linarith only [hF1, hp3]
      have hc0 : 0 ≤ c := by linarith only [hc, hB0]
      have k := mul_le_mul_of_nonneg_left this hc0
      linarith only [k, hc]
    linarith only [k4, hB0]

end Mathri.Atan
