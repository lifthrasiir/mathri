/-
The binary32 `atan` kernel of `Mathri.Atan.F32.AnyMode.Kernel` around any core `K` (`atanKerGM`;
`Mathri.Atan.atanKerM` is `atanKerGM` around `Mathri.Atan.atKM`), in a rounding mode `m`: for a
core within `arctan q/2^50 + 2^-48` of `arctan q` on `q ∈ [0, 1]`, with `K(±0) = ±0` (`AtCoreOK`:
the FMA-free `atKM` and the core with FMA `atKFmaM`), within `2^-30` of `arctan |x|` for
`|x| ≥ 2^-12`, relatively. The proof is that of the FMA-free kernel; `outGM_sub` and `outGM_add`
serve `atan2f` too.
-/
module

import Mathri.Atan.F32.AnyMode.AsinRed
public import Mathri.Atan.F32.AnyMode.Kernel
public import Mathri.Atan.F32.P0.Core
import Mathri.Atan.F32.AnyMode.Core
import Mathri.Atan.F32.AnyMode.Err
public import Mathri.Atan.F32.AtanKer
import Mathri.F64.ModeDiv

@[expose] public section

namespace Mathri.Atan

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf word_abs_toNat)
open Mathri.IR (Mode)

/-- What the kernels need of a core `K` in any mode: within `arctan q/2^50 + 2^-48` of `arctan q`
on `q ∈ [0, 1]`, and `K(±0) = ±0`. -/
structure AtCoreOK (K : Binary64 → Binary64) : Prop where
  spec : ∀ {q : Binary64}, Fin64 q → 0 ≤ val q → val q ≤ 1 →
    Fin64 (K q) ∧ |val (K q) - Real.arctan (val q)| ≤ Real.arctan (val q) / 2 ^ 50 + 1 / 2 ^ 48
  zero : ∀ {q : Binary64}, Fin64 q → val q = 0 → Fin64 (K q) ∧ val (K q) = 0

/-- The FMA-free core. -/
theorem atKM_ok (m : Mode) {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d) :
    AtCoreOK (atKM m W) :=
  ⟨fun hq h0 h1 => atKM_spec m hI hq h0 h1, fun hq h0 => atKM_zero m hI hq h0⟩

/-- The core with FMA. -/
theorem atKFmaM_ok (m : Mode) {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d) :
    AtCoreOK (atKFmaM m W) :=
  ⟨fun hq h0 h1 => atKFmaM_spec m hI hq h0 h1, fun hq h0 => atKFmaM_zero m hI hq h0⟩

section
variable (m : Mode) (K : Binary64 → Binary64)

/-- `|atan|` on `ax` around the core `K` in the mode `m`. -/
def atanKerGM (ax : BitVec 32) : Binary64 :=
  if ax.toNat < (0x3f800001#32).toNat then K (ofWM m ax)
  else sub64M m (f64w wPI2) (K (div64M m (f64w wOne) (ofWM m ax)))

end

/-- `arctan` is `1`-Lipschitz on `[0, ∞)`. -/
private theorem atan_lip {q Q : ℝ} (hq : 0 ≤ q) (hQ : 0 ≤ Q) :
    |Real.arctan q - Real.arctan Q| ≤ |q - Q| := by
  have hp : 0 ≤ q * Q := mul_nonneg hq hQ
  refine (Mathri.Real.abs_arctan_sub_le (by linarith only [hp])).trans ?_
  exact div_le_self (abs_nonneg _) (by linarith only [hp])

/-- The last step outside the core, on real numbers. -/
private theorem outM_real {Y r F : ℝ} (hY : |Y - F| ≤ 1 / 2 ^ 42)
    (hr : |r - Y| ≤ |Y| / 2 ^ 52 + 1 / 2 ^ 100) (hF : 3 / 4 ≤ F) (hF4 : F ≤ 4) :
    |r - F| ≤ F / 2 ^ 30 := by
  have hYa : |Y| ≤ 5 := by
    have := abs_le_of_sub hY; rw [abs_of_nonneg (a := F) (by linarith only [hF])] at this
    linarith only [this, hF4]
  have e : r - F = (r - Y) + (Y - F) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  linarith only [hr, hY, hYa, hF]

section
variable (m : Mode) {K : Binary64 → Binary64} (hK : AtCoreOK K)
include hK

/-- The core on an argument within `2^-45` of `Q ∈ [0, 1]`: within `Q/2^45 + 2^-47` of
`arctan Q`. -/
theorem outKG {q : Binary64} {Q : ℝ} (hf : Fin64 q) (h0 : 0 ≤ val q) (h1 : val q ≤ 1)
    (hQ0 : 0 ≤ Q) (hq : |val q - Q| ≤ Q / 2 ^ 46 + 1 / 2 ^ 99) :
    Fin64 (K q) ∧ |val (K q) - Real.arctan Q| ≤ Q / 2 ^ 45 + 1 / 2 ^ 47 := by
  obtain ⟨kf, hK⟩ := hK.spec hf h0 h1
  refine ⟨kf, ?_⟩
  have hl := atan_lip h0 hQ0
  have ha : Real.arctan (val q) ≤ val q := Real.arctan_le_self h0
  have hqa := (abs_le.1 hq).2
  have e : val (K q) - Real.arctan Q = (val (K q) - Real.arctan (val q)) +
      (Real.arctan (val q) - Real.arctan Q) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  linarith only [hK, hl, ha, hqa, hq, hQ0]

/-- The core alone, from `QOkM`, for `Q = 0` or `Q ≥ 2^-13`: within `2^-30` of `arctan Q`. -/
private theorem outKG_rel {q : Binary64} {Q : ℝ} (h : QOkM q Q) (hQ : Q = 0 ∨ 1 / 2 ^ 13 ≤ Q) :
    Fin64 (K q) ∧
      |val (K q) - Real.arctan Q| ≤ Real.arctan Q / 2 ^ 30 := by
  obtain ⟨hf, h0, h1, hq, hQ0, hQ1, hz⟩ := h
  rcases hQ with hQ | hQ
  · obtain ⟨kf, kv⟩ := hK.zero hf (hz hQ)
    refine ⟨kf, ?_⟩
    rw [kv, hQ, Real.arctan_zero]; norm_num
  · obtain ⟨kf, hK⟩ := outKG hK hf h0 h1 hQ0 hq
    refine ⟨kf, hK.trans ?_⟩
    have hA : Q / 2 ≤ Real.arctan Q := by
      refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan hQ0)
      have : Q ^ 2 ≤ 1 := pow_le_one₀ hQ0 hQ1
      exact div_le_div_of_nonneg_left hQ0 (by positivity) (by linarith only [this])
    linarith only [hA, hQ]

/-- `C - K` with `C` within `c0/2^54` of `c0` and `F = c0 - arctan Q ≥ 3/4`. -/
theorem outGM_sub {q : Binary64} {Q : ℝ} (hf : Fin64 q) (h0 : 0 ≤ val q) (h1 : val q ≤ 1)
    (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (hq : |val q - Q| ≤ Q / 2 ^ 46 + 1 / 2 ^ 99)
    {C : Binary64} {c0 F : ℝ} (hCf : Fin64 C) (hC : |val C - c0| ≤ c0 / 2 ^ 54)
    (hc4 : c0 ≤ 4) (hF : F = c0 - Real.arctan Q) (hF3 : 3 / 4 ≤ F) (hF4 : F ≤ 4) :
    Fin64 (sub64M m C (K q)) ∧ |val (sub64M m C (K q)) - F| ≤ F / 2 ^ 30 := by
  obtain ⟨kf, hK⟩ := outKG hK hf h0 h1 hQ0 hq
  have hA0 := Real.arctan_nonneg.2 hQ0
  have hA1 := Real.arctan_le_self hQ0
  have hY : |val C - val (K q) - F| ≤ 1 / 2 ^ 42 := by
    have e : val C - val (K q) - F = (val C - c0) - (val (K q) - Real.arctan Q) := by
      rw [hF]; ring
    rw [e]; refine (abs_sub _ _).trans ?_
    linarith only [hC, hK, hc4, hQ1]
  have hYa := abs_le_of_sub hY
  rw [abs_of_nonneg (a := F) (by linarith only [hF3])] at hYa
  obtain ⟨rf, er⟩ := subM_err m hCf kf (by rw [big1023]; linarith only [hYa, hF4])
  exact ⟨rf, outM_real hY (wM er) hF3 hF4⟩

/-- `C + K` with `C` within `c0/2^54` of `c0` and `F = c0 + arctan Q ≥ 3/4`. -/
theorem outGM_add {q : Binary64} {Q : ℝ} (hf : Fin64 q) (h0 : 0 ≤ val q) (h1 : val q ≤ 1)
    (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (hq : |val q - Q| ≤ Q / 2 ^ 46 + 1 / 2 ^ 99)
    {C : Binary64} {c0 F : ℝ} (hCf : Fin64 C) (hC : |val C - c0| ≤ c0 / 2 ^ 54)
    (hc4 : c0 ≤ 4) (hF : F = c0 + Real.arctan Q) (hF3 : 3 / 4 ≤ F) (hF4 : F ≤ 4) :
    Fin64 (add64M m C (K q)) ∧ |val (add64M m C (K q)) - F| ≤ F / 2 ^ 30 := by
  obtain ⟨kf, hK⟩ := outKG hK hf h0 h1 hQ0 hq
  have hY : |val C + val (K q) - F| ≤ 1 / 2 ^ 42 := by
    have e : val C + val (K q) - F = (val C - c0) + (val (K q) - Real.arctan Q) := by
      rw [hF]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [hC, hK, hc4, hQ1]
  have hYa := abs_le_of_sub hY
  rw [abs_of_nonneg (a := F) (by linarith only [hF3])] at hYa
  obtain ⟨rf, er⟩ := addM_err m hCf kf (by rw [big1023]; linarith only [hYa, hF4])
  exact ⟨rf, outM_real hY (wM er) hF3 hF4⟩

end

section
variable (m : Mode) {K : Binary64 → Binary64} (hK : AtCoreOK K)
include hK

set_option maxRecDepth 4000 in
/-- **The `atan` kernel in any mode**, for `|x| ≥ 2^-12`. -/
theorem atanKerGM_spec {x : Binary32} (hx : F32.Fin32 x) (h12 : 1 / 2 ^ 12 ≤ |F32.val x|) :
    Fin64 (atanKerGM m K (wordOf x &&& 0x7fffffff#32)) ∧
      |val (atanKerGM m K (wordOf x &&& 0x7fffffff#32)) - Real.arctan (|F32.val x|)| ≤
        Real.arctan (|F32.val x|) / 2 ^ 30 := by
  obtain ⟨fa, va, -⟩ := ofWM_spec m hx
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 :=
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have h1 := word_lt_one_iff hx
  have hb := word_gt_one hx
  have hb2 := F32.abs_val_lt x hx
  have hA0 := abs_nonneg (F32.val x)
  unfold atanKerGM
  split_ifs with hc
  · have hQ : QOkM (ofWM m (wordOf x &&& 0x7fffffff#32)) |F32.val x| :=
      ⟨fa, va ▸ hA0, va ▸ h1.1 hc, by rw [va, sub_self, abs_zero]; positivity, hA0, h1.1 hc,
        fun h => va.trans h⟩
    exact outKG_rel hK hQ (Or.inr (by linarith only [h12]))
  · rw [word_abs_toNat _ hw, show (0x3f800001#32).toNat = 0x3f800001 from rfl] at hc
    have hA := hb (by omega)
    have hA2 : |F32.val x| ≤ 2 ^ 128 := hb2.le.trans_eq (by norm_num)
    set A := |F32.val x| with hAd
    obtain ⟨fOne, vOne⟩ := wOne_spec
    have hApos : 0 < A := by linarith only [hA]
    have hQ1 : 1 / A ≤ 1 - 1 / 2 ^ 24 := by
      rw [div_le_iff₀ hApos]; linarith only [hA]
    have hQ0 : 0 < 1 / A := by positivity
    have hqr : |val (f64w wOne) / val (ofWM m (wordOf x &&& 0x7fffffff#32))| ≤ 2 ^ (1023 : ℤ) := by
      rw [vOne, va, abs_of_pos hQ0, big1023]; linarith only [hQ1]
    obtain ⟨qf, eq⟩ := divM_err m fOne fa (by rw [va]; exact hApos.ne') hqr
    have qn := divM_nonneg m fOne fa (by rw [vOne]; norm_num) (by rw [va]; exact hApos) hqr
    replace eq := wM eq
    rw [vOne, va, abs_of_pos hQ0] at eq
    have hq1 : val (div64M m (f64w wOne) (ofWM m (wordOf x &&& 0x7fffffff#32))) ≤ 1 := by
      have := (abs_le.1 eq).2; linarith only [this, hQ1]
    have hF : Real.arctan A = Real.pi / 2 - Real.arctan (1 / A) := by
      have := Real.arctan_inv_of_pos hApos
      rw [one_div, this]; ring
    have hT := Mathri.Real.arctan_le_pi_div_four (by linarith only [hQ1] : 1 / A ≤ 1)
    have hT0 := Real.arctan_nonneg.2 hQ0.le
    have hp3 := Real.pi_gt_three
    have hp4 := Real.pi_le_four
    obtain ⟨fC, hC⟩ := wPI2_spec
    exact outGM_sub m hK qf qn hq1 hQ0.le (by linarith only [hQ1]) (by linarith only [eq, hQ0])
      fC (by linarith only [hC]) (by linarith only [hp4]) hF
      (by linarith only [hF, hT, hp3]) (by linarith only [hF, hT0, hp4])

end

end Mathri.Atan
