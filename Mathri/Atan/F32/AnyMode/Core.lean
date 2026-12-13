/-
The binary32 `atan` core in a rounding mode `m` (`Mathri.Atan.atKM`): for a finite binary64 `q`
in `[0, 1]`, `K(q)` is finite and within `arctan q/2^50 + 2^-48` of `arctan q` (`atKM_spec`);
at `q = 0` it is `±0` (`atKM_zero`).
-/
module

public import Mathri.Atan.F32.AnyMode.Red
public import Mathri.Atan.F32.AnyMode.Err
public import Mathri.Atan.F32.Core
public import Mathri.F64.ModeDiv

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

section
variable (m : Mode) {a b : Binary64}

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

end

set_option maxHeartbeats 1000000 in
/-- **The core in any mode**, on `q ∈ [0, 1]`. -/
theorem atKM_spec (m : Mode) {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    {q : Binary64} (hq : Fin64 q) (h0 : 0 ≤ val q) (h1 : val q ≤ 1) :
    Fin64 (atKM m W q) ∧
      |val (atKM m W q) - Real.arctan (val q)| ≤ Real.arctan (val q) / 2 ^ 50 + 1 / 2 ^ 48 := by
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
  obtain ⟨i, hi64, htf, htv, hQi, -, hbits⟩ := at_redM m hq h0 h1
  set s := add64M m (mul64M m q (f64w w64)) (f64w wSH) with hs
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
  -- p, d, h
  obtain ⟨fOne, vOne⟩ := wOne_spec
  have hqa : |val q| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1
  have hta : |val t| ≤ 1 := by rw [htv, abs_of_nonneg ht0]; exact ht1
  obtain ⟨gp, ep, hpa⟩ := mulW m hq htf hqa hta (by norm_num)
  have hqt0 : 0 ≤ val q * val t := by rw [htv]; exact mul_nonneg h0 ht0
  have hqt1 : val q * val t ≤ 1 := by
    rw [htv]; exact (mul_le_mul h1 ht1 ht0 zero_le_one).trans_eq (one_mul 1)
  have hpnn : -1 / 4 ≤ val (mul64M m q t) := by
    have := (abs_le.1 ep).1
    rw [abs_of_nonneg hqt0] at this
    linarith only [this, hqt0, hqt1]
  have hpa' : |val (mul64M m q t)| ≤ 2 := by
    have := abs_le_of_sub ep; rw [abs_of_nonneg hqt0] at this; linarith only [this, hqt1]
  obtain ⟨gd, ed, -⟩ := addW m fOne gp (by rw [vOne]) hpa' (by norm_num)
  set dd := add64M m (f64w wOne) (mul64M m q t) with hdd
  have hd2 : 1 / 2 ≤ val dd := by
    have h4 := (abs_le.1 ed).1
    have h3 : |val (f64w wOne) + val (mul64M m q t)| ≤ 3 := by
      refine (abs_add_le _ _).trans ?_; rw [vOne]; norm_num; linarith only [hpa']
    rw [vOne] at h4 h3
    linarith only [h3, hpnn, h4]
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
  obtain ⟨gb3, eb3, ab3⟩ := mulW m gS f3 aS a3 (by norm_num)
  obtain ⟨ga2, ea2, aa2⟩ := addW m f2 gb3 a2 ab3 (by norm_num)
  obtain ⟨gb2, eb2, ab2⟩ := mulW m gS ga2 aS aa2 (by norm_num)
  obtain ⟨gP, eP, aP⟩ := addW m f1 gb2 a1 ab2 (by norm_num)
  obtain ⟨gmP, emP, amP⟩ := mulW m gm gP am aP (by norm_num)
  obtain ⟨gy, ey, ay⟩ := addW m gh gmP hha amP (by norm_num)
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
  have hK : atKM m W q = add64M m (ExecFloat.Binary.ofNatBits (W.T.getD i 0).toNat)
      (atPolyM m W h) := by
    change add64M m (atTab W.T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s))) _ = _
    rw [htab]
  refine ⟨hK ▸ gr, ?_⟩
  rw [hK]
  rw [v1, v2, v3, vOne, htv] at *
  exact atKM_real h0 h1 ht0 ht1 hQi eT r1 r2 r3 en ep ed eh eS em eb3 ea2 eb2 eP emP ey er

/-- **The core at `0` in any mode**: `K(±0) = ±0`. -/
theorem atKM_zero (m : Mode) {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    {q : Binary64} (hq : Fin64 q) (h0 : val q = 0) : Fin64 (atKM m W q) ∧ val (atKM m W q) = 0 := by
  obtain ⟨i, -, htf, htv, -, hi0, hbits⟩ := at_redM m hq h0.ge (by rw [h0]; norm_num)
  have hi := hi0 h0
  subst hi
  simp only [Nat.cast_zero, zero_div] at htv
  set s := add64M m (mul64M m q (f64w w64)) (f64w wSH) with hs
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
  have add0 : ∀ {a b : Binary64}, Fin64 a → Fin64 b → val a = 0 → val b = 0 →
      Fin64 (add64M m a b) ∧ val (add64M m a b) = 0 := by
    intro a b ha hb hva hvb
    obtain ⟨f, v⟩ := addM_spec m ha hb (by rw [hva, hvb, big1023]; norm_num)
    rw [hva, hvb, add_zero, roundAtM_of_onGrid m g0] at v
    exact ⟨f, v⟩
  have addf : ∀ {a b : Binary64}, Fin64 a → Fin64 b → |val a| ≤ 1 → val b = 0 →
      Fin64 (add64M m a b) := by
    intro a b ha hb haa hvb
    exact (addM_spec m ha hb (by rw [hvb, add_zero, big1023]; linarith only [haa])).1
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
  obtain ⟨hpf, hpv⟩ := mul0 hq htf (by rw [h0, zero_mul])
  obtain ⟨hdf, hdv⟩ := addM_spec m fOne hpf (by rw [vOne, hpv, big1023]; norm_num)
  have g1 : OnGrid (1 : ℝ) := by simpa using onGrid_int 1 (by norm_num)
  rw [vOne, hpv, add_zero, roundAtM_of_onGrid m g1] at hdv
  set h := div64M m (sub64M m q t) (add64M m (f64w wOne) (mul64M m q t)) with hh
  obtain ⟨hhf, hhv⟩ := divM_spec m hnf hdf (by rw [hdv]; norm_num)
    (by rw [hnv, hdv, big1023]; norm_num)
  rw [hnv, zero_div, roundAtM_of_onGrid m g0] at hhv
  -- the polynomial at h = 0
  obtain ⟨gS, vS⟩ := mul0 hhf hhf (by rw [hhv, zero_mul])
  obtain ⟨gm, vm⟩ := mul0 hhf gS (by rw [hhv, zero_mul])
  obtain ⟨gb3, vb3⟩ := mul0 gS f3 (by rw [vS, zero_mul])
  have ga2 := addf f2 gb3 c2a vb3
  obtain ⟨gb2, vb2⟩ := mul0 gS ga2 (by rw [vS, zero_mul])
  have gP := addf f1 gb2 c1a vb2
  obtain ⟨gmP, vmP⟩ := mul0 gm gP (by rw [vm, zero_mul])
  obtain ⟨gy, vy⟩ := add0 hhf gmP hhv vmP
  obtain ⟨gr, vr⟩ := add0 fT gy vT vy
  have hK : atKM m W q = add64M m (ExecFloat.Binary.ofNatBits (W.T.getD 0 0).toNat)
      (atPolyM m W h) := by
    change add64M m (atTab W.T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s))) _ = _
    rw [htab]
  rw [hK]
  exact ⟨gr, vr⟩

end Mathri.Atan
