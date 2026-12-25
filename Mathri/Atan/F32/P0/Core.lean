/-
The core of the binary32 `atan` with FMA (`atKFmaIR`), shared by the `p0` programs of `atanf`,
`asinf`, `acosf` and `atan2f`: as `Mathri.Atan.atKIR`, with three more FMAs,

    s = fma(q, 64, SH)                 t = (s - SH)·2^-6
    h = (q - t)/fma(q, t, 1)           S = h·h
    y = fma(h·S, fma(S, fma(S, C3, C2), C1), h)
    K = T[i] + y

In any rounding mode `m` (`atKFmaM`), for a finite binary64 `q ∈ [0, 1]`, `K(q)` is finite and
within `arctan q/2^50 + 2^-48` of `arctan q` (`atKFmaM_spec`), and `K(±0) = ±0`
(`atKFmaM_zero`): the bounds of the FMA-free `Mathri.Atan.atKM_spec`, `atKM_zero`.
-/
module

import Mathri.Atan.F32.AnyMode.Red
import Mathri.Atan.F32.P0.Red
import Mathri.Atan.F32.P0.Err
public import Mathri.Atan.F32.Core
import Mathri.F64.ModeDiv
public import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The program and its model -/

/-- `y ≈ arctan h` with FMA, in a context `[h, …]`. -/
def atPolyFmaIR (W : AtWords) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- S: [S, h, …]
  .note (.rem "arctan h = h + h^3 * (C1 + C2*h^2 + C3*h^4), S = h^2.") <|
  .let_ "S" (.mul64 (v# 0) (v# 0))
    (.fma64 (.mul64 (v# 1) (v# 0))
      (.fma64 (v# 0) (.fma64 (v# 0) (.f64 W.wC3) (.f64 W.wC2)) (.f64 W.wC1)) (v# 1))

/-- `K(q)` with FMA, in a context `[q, …]`. -/
def atKFmaIR (W : AtWords) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- s: [s, q, …]
  .note (.rem "arctan q for 0 <= q <= 1: with t = i/64 next to q, arctan q = arctan t + arctan
      h, h = (q - t)/(1 + q*t).
      s = 64q + 1.5*2^52 holds i = round(64q) in its low bits.") <|
  .let_ "s" (.fma64 (v# 0) (.f64 w64) (.f64 wSH))
  -- t: [t, s, q, …]
  (.let_ "t" (.mul64 (.sub64 (v# 0) (.f64 wSH)) (.f64 wI64))
  -- h: [h, t, s, q, …]
  (.let_ "h" (.div64 (.sub64 (v# 2) (v# 0)) (.fma64 (v# 2) (v# 0) (.f64 wOne)))
  (.note (.rem "arctan(i/64) from the table plus arctan h.") <|
   .add64 (.ofBits64 (.table "" W.T (.trunc (.bits64 (v# 2)))))
    (atPolyFmaIR W))))

section
variable (m : Mode)

/-- `y ≈ arctan h` with FMA in the mode `m`. -/
def atPolyFmaM (W : AtWords) (h : Binary64) : Binary64 :=
  let S := mul64M m h h
  fma64M m (mul64M m h S) (fma64M m S (fma64M m S (f64w W.wC3) (f64w W.wC2)) (f64w W.wC1)) h

/-- The core with FMA in the mode `m`. -/
def atKFmaM (W : AtWords) (q : Binary64) : Binary64 :=
  let s := fma64M m q (f64w w64) (f64w wSH)
  let t := mul64M m (sub64M m s (f64w wSH)) (f64w wI64)
  add64M m (atTab W.T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)))
    (atPolyFmaM m W (div64M m (sub64M m q t) (fma64M m q t (f64w wOne))))

end

private theorem atPolyFmaIR_evalM (m : Mode) (pool : Nat → Binary32) (W : AtWords) {Γ : List Ty}
    (h : Binary64) (ρ : Env Γ) : (atPolyFmaIR W).evalM m pool (.cons h ρ) = atPolyFmaM m W h := by
  simp only [atPolyFmaIR, Exp.evalM, Env.get]
  rfl

theorem atKFmaIR_evalM (m : Mode) (pool : Nat → Binary32) (W : AtWords) {Γ : List Ty}
    (q : Binary64) (ρ : Env Γ) : (atKFmaIR W).evalM m pool (.cons q ρ) = atKFmaM m W q := by
  simp only [atKFmaIR, Exp.evalM, Env.get, atPolyFmaIR_evalM]
  rfl

/-! ## The core in any mode -/

section
variable (m : Mode) {a b c : Binary64}

/-- A product in the mode `m`, with numerals. -/
private theorem mulW {A B : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hA : |val a| ≤ A) (hB : |val b| ≤ B)
    (hAB : A * B ≤ 2 ^ 64) :
    Fin64 (mul64M m a b) ∧ |val (mul64M m a b) - val a * val b| ≤
      |val a * val b| / 2 ^ 52 + 1 / 2 ^ 100 ∧ |val (mul64M m a b)| ≤ 2 * (A * B) + 1 := by
  obtain ⟨f, e, b⟩ := rm_mul m ha hb hA hB hAB
  exact ⟨f, wM e, b⟩

/-- A sum in the mode `m`, with numerals. -/
private theorem addW {A B : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hA : |val a| ≤ A) (hB : |val b| ≤ B)
    (hAB : A + B ≤ 2 ^ 64) :
    Fin64 (add64M m a b) ∧ |val (add64M m a b) - (val a + val b)| ≤
      |val a + val b| / 2 ^ 52 + 1 / 2 ^ 100 ∧ |val (add64M m a b)| ≤ 2 * (A + B) + 1 := by
  obtain ⟨f, e, b⟩ := rm_add m ha hb hA hB hAB
  exact ⟨f, wM e, b⟩

/-- An FMA in the mode `m`, with numerals. -/
private theorem fmaW {A B C : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c) (hA : |val a| ≤ A)
    (hB : |val b| ≤ B) (hC : |val c| ≤ C) (hABC : A * B + C ≤ 2 ^ 64) :
    Fin64 (fma64M m a b c) ∧ |val (fma64M m a b c) - (val a * val b + val c)| ≤
      |val a * val b + val c| / 2 ^ 52 + 1 / 2 ^ 100 ∧
      |val (fma64M m a b c)| ≤ 2 * (A * B + C) + 1 := by
  obtain ⟨f, e, b⟩ := rm_fma m ha hb hc hA hB hC hABC
  exact ⟨f, wM e, b⟩

end

set_option maxHeartbeats 1000000 in
/-- **The core with FMA in any mode**, on `q ∈ [0, 1]`. -/
theorem atKFmaM_spec (m : Mode) {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    {q : Binary64} (hq : Fin64 q) (h0 : 0 ≤ val q) (h1 : val q ≤ 1) :
    Fin64 (atKFmaM m W q) ∧
      |val (atKFmaM m W q) - Real.arctan (val q)| ≤
        Real.arctan (val q) / 2 ^ 50 + 1 / 2 ^ 48 := by
  obtain ⟨hb1, hb2, hb3⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨d1, d2⟩, d3⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  have r1 : |(c1 : ℝ) + 1 / 3| ≤ 1 / 2 ^ 54 := by
    have := cast_abs_le' hb1; push_cast at this; exact this
  have r2 : |(c2 : ℝ) - 1 / 5| ≤ 1 / 2 ^ 55 := by
    have := cast_abs_le' hb2; push_cast at this; exact this
  have r3 : |(c3 : ℝ) + 1 / 7| ≤ 1 / 2 ^ 55 := by
    have := cast_abs_le' hb3; push_cast at this; exact this
  have a1 : |val (f64w W.wC1)| ≤ 1 := by
    rw [v1]; obtain ⟨l, r⟩ := abs_le.1 r1; exact abs_le.2 ⟨by linarith, by linarith⟩
  have a2 : |val (f64w W.wC2)| ≤ 1 := by
    rw [v2]; obtain ⟨l, r⟩ := abs_le.1 r2; exact abs_le.2 ⟨by linarith, by linarith⟩
  have a3 : |val (f64w W.wC3)| ≤ 1 := by
    rw [v3]; obtain ⟨l, r⟩ := abs_le.1 r3; exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the reduction
  obtain ⟨i, hi64, htf, htv, hQi, -, hbits⟩ := at_redFmaM m hq h0 h1
  set s := fma64M m q (f64w w64) (f64w wSH) with hs
  set t := mul64M m (sub64M m s (f64w wSH)) (f64w wI64) with ht
  have ht0 : (0 : ℝ) ≤ i / 64 := by positivity
  have ht1 : (i : ℝ) / 64 ≤ 1 := by
    rw [div_le_one (by norm_num)]; exact_mod_cast hi64
  have htab : atTab W.T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)) =
      ExecFloat.Binary.ofNatBits (W.T.getD i 0).toNat := by
    unfold atTab; rw [hI.len, hbits]
  obtain ⟨fT, eT⟩ := hI.tab_spec hi64
  -- n = q - t, rounded
  obtain ⟨hnf, en⟩ := subM_err m hq htf (by
    rw [htv]; refine hQi.trans ?_; rw [big1023]; norm_num)
  replace en := wM en
  rw [htv] at en
  have hna : |val (sub64M m q t)| ≤ 1 := by
    have := abs_le_of_sub en; linarith only [this, hQi]
  -- d = q·t + 1, one FMA; h = n/d
  obtain ⟨fOne, vOne⟩ := wOne_spec
  have hqa : |val q| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1
  have hta : |val t| ≤ 1 := by rw [htv, abs_of_nonneg ht0]; exact ht1
  obtain ⟨gd, ed, -⟩ := fmaW m hq htf fOne hqa hta (by rw [vOne]) (by norm_num)
  set dd := fma64M m q t (f64w wOne) with hdd
  have hqt0 : 0 ≤ val q * val t := by rw [htv]; exact mul_nonneg h0 ht0
  have hqt1 : val q * val t ≤ 1 := by
    rw [htv]; exact (mul_le_mul h1 ht1 ht0 zero_le_one).trans_eq (one_mul 1)
  have hd2 : 1 / 2 ≤ val dd := by
    have h4 := (abs_le.1 ed).1
    rw [vOne, abs_of_nonneg (by linarith only [hqt0])] at h4
    linarith only [h4, hqt0, hqt1]
  obtain ⟨gh, eh⟩ := divM_err m hnf gd (ne_of_gt (by linarith only [hd2])) (by
    rw [abs_div, abs_of_pos (a := val dd) (by linarith only [hd2]),
      div_le_iff₀ (by linarith only [hd2]), big1023]
    have := mul_le_mul_of_nonneg_left hd2 (by norm_num : (0 : ℝ) ≤ 2 ^ 1023)
    norm_num at this ⊢; linarith only [this, hna])
  replace eh := wM eh
  have hha : |val (div64M m (sub64M m q t) dd)| ≤ 3 := by
    have := abs_le_of_sub eh
    have hq2 : |val (sub64M m q t) / val dd| ≤ 2 := by
      rw [abs_div, abs_of_pos (a := val dd) (by linarith only [hd2]),
        div_le_iff₀ (by linarith only [hd2])]
      linarith only [hna, hd2]
    linarith only [this, hq2]
  -- the polynomial
  set h := div64M m (sub64M m q t) dd with hh
  obtain ⟨gS, eS, aS⟩ := mulW m gh gh hha hha (by norm_num)
  obtain ⟨gm, em, am⟩ := mulW m gh gS hha aS (by norm_num)
  obtain ⟨gb, eb, ab⟩ := fmaW m gS f3 f2 aS a3 a2 (by norm_num)
  obtain ⟨gP, eP, aP⟩ := fmaW m gS gb f1 aS ab a1 (by norm_num)
  obtain ⟨gy, ey, ay⟩ := fmaW m gm gP gh am aP hha (by norm_num)
  have aT : |val (ExecFloat.Binary.ofNatBits (W.T.getD i 0).toNat : Binary64)| ≤ 2 := by
    have hA : Real.arctan (i / 64) ≤ 1 := (Real.arctan_le_self ht0).trans ht1
    have hA0 : 0 ≤ Real.arctan (i / 64) := Real.arctan_nonneg.2 ht0
    have := abs_le_of_sub eT
    rw [abs_of_nonneg hA0] at this
    have hu1 : (1 + 1 / 64) * u ≤ 1 := by rw [u_eq]; norm_num
    have hp : (1 + 1 / 64) * u * Real.arctan (i / 64) ≤ 1 :=
      (mul_le_mul hu1 hA hA0 (by norm_num)).trans (by norm_num)
    linarith only [this, hp, hA]
  obtain ⟨gr, er, -⟩ := addW m fT gy aT ay (by norm_num)
  have hK : atKFmaM m W q = add64M m (ExecFloat.Binary.ofNatBits (W.T.getD i 0).toNat)
      (atPolyFmaM m W h) := by
    change add64M m (atTab W.T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s))) _ = _
    rw [htab]
  refine ⟨hK ▸ gr, ?_⟩
  rw [hK]
  rw [v1, v2, v3, vOne, htv] at *
  exact atKFmaM_real h0 h1 ht0 ht1 hQi eT r1 r2 r3 en ed eh eS em eb eP ey er

/-- **The core with FMA at `0` in any mode**: `K(±0) = ±0`. -/
theorem atKFmaM_zero (m : Mode) {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    {q : Binary64} (hq : Fin64 q) (h0 : val q = 0) :
    Fin64 (atKFmaM m W q) ∧ val (atKFmaM m W q) = 0 := by
  obtain ⟨i, -, htf, htv, -, hi0, hbits⟩ := at_redFmaM m hq h0.ge (by rw [h0]; norm_num)
  have hi := hi0 h0
  subst hi
  simp only [Nat.cast_zero, zero_div] at htv
  set s := fma64M m q (f64w w64) (f64w wSH) with hs
  set t := mul64M m (sub64M m s (f64w wSH)) (f64w wI64) with ht
  have htab : atTab W.T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)) =
      ExecFloat.Binary.ofNatBits (W.T.getD 0 0).toNat := by
    unfold atTab; rw [hI.len, hbits]
  obtain ⟨fT, eT⟩ := hI.tab_spec (i := 0) (by norm_num)
  simp only [Nat.cast_zero, zero_div, Real.arctan_zero, mul_zero] at eT
  have vT : val (ExecFloat.Binary.ofNatBits (W.T.getD 0 0).toNat : Binary64) = 0 := by
    simpa using eT
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨d1, d2⟩, d3⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨fOne, vOne⟩ := wOne_spec
  have g0 : OnGrid 0 := ⟨0, 0, by simp, by norm_num, by norm_num⟩
  have mul0 : ∀ {a b : Binary64}, Fin64 a → Fin64 b → val a * val b = 0 →
      Fin64 (mul64M m a b) ∧ val (mul64M m a b) = 0 := by
    intro a b ha hb hv
    obtain ⟨f, v⟩ := mulM_exact m ha hb (by rw [hv, big1023]; norm_num) (by rw [hv]; exact g0)
    exact ⟨f, v.trans hv⟩
  have fma1 : ∀ {a b c : Binary64}, Fin64 a → Fin64 b → Fin64 c → val a = 0 → |val c| ≤ 1 →
      Fin64 (fma64M m a b c) ∧ val (fma64M m a b c) = Model.roundAt fmt (val c) m := by
    intro a b c ha hb hc hva hvc
    obtain ⟨f, v⟩ := atFmaM_spec m ha hb hc (by
      rw [hva, zero_mul, zero_add, big1023]
      linarith only [hvc, show (1 : ℝ) ≤ 2 ^ 1023 by norm_num])
    rw [hva, zero_mul, zero_add] at v
    exact ⟨f, v⟩
  have c1a : |val (f64w W.wC1)| ≤ 1 := by
    rw [v1]; have := cast_abs_le' hI.bnd.1; push_cast at this
    obtain ⟨l, r⟩ := abs_le.1 this; exact abs_le.2 ⟨by linarith, by linarith⟩
  have c2a : |val (f64w W.wC2)| ≤ 1 := by
    rw [v2]; have := cast_abs_le' hI.bnd.2.1; push_cast at this
    obtain ⟨l, r⟩ := abs_le.1 this; exact abs_le.2 ⟨by linarith, by linarith⟩
  -- every step is exact
  obtain ⟨hnf, hnv⟩ := subM_exact m hq htf (by rw [h0, htv, big1023]; norm_num)
    (by rw [h0, htv, sub_zero]; exact g0)
  rw [h0, htv, sub_zero] at hnv
  have g1 : OnGrid (1 : ℝ) := by simpa using onGrid_int 1 (by norm_num)
  obtain ⟨hdf, hdv⟩ := fma1 hq htf fOne h0 (by rw [vOne]; norm_num)
  rw [vOne, roundAtM_of_onGrid m g1] at hdv
  set h := div64M m (sub64M m q t) (fma64M m q t (f64w wOne)) with hh
  obtain ⟨hhf, hhv⟩ := divM_spec m hnf hdf (by rw [hdv]; norm_num)
    (by rw [hnv, hdv, big1023]; norm_num)
  rw [hnv, zero_div, roundAtM_of_onGrid m g0] at hhv
  -- the polynomial at h = 0
  obtain ⟨gS, vS⟩ := mul0 hhf hhf (by rw [hhv, zero_mul])
  obtain ⟨gm, vm⟩ := mul0 hhf gS (by rw [hhv, zero_mul])
  obtain ⟨gb, -⟩ := fma1 gS f3 f2 vS c2a
  obtain ⟨gP, -⟩ := fma1 gS gb f1 vS c1a
  obtain ⟨gy, vy⟩ := fma1 gm gP hhf vm (by rw [hhv]; norm_num)
  rw [hhv, roundAtM_of_onGrid m g0] at vy
  obtain ⟨gr, vr⟩ := addM_spec m fT gy (by rw [vT, vy, big1023]; norm_num)
  rw [vT, vy, add_zero, roundAtM_of_onGrid m g0] at vr
  have hK : atKFmaM m W q = add64M m (ExecFloat.Binary.ofNatBits (W.T.getD 0 0).toNat)
      (atPolyFmaM m W h) := by
    change add64M m (atTab W.T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s))) _ = _
    rw [htab]
  rw [hK]
  exact ⟨gr, vr⟩

end Mathri.Atan
