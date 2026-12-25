/-
`asinhf`, `acoshf` and `atanhf` on the half-angle kernels (`Mathri.Asinh.F32.HalfFn`) against their
promises: within `2^p` ulp, for a polynomial good enough, around a faithful program
(`asHalfFn_spec`, `acHalfFn_spec`, `atHalfFn_spec`), which for `atanhf` gives `x` on the tiny inputs
(`fastAtanhf_tiny`).
-/
module

public import Mathri.Asinh.F32.HalfLarge
public import Mathri.Asinh.F32.P0.FastFn
public import Mathri.Asinh.F32.Pn.Wrap

@[expose] public section

namespace Mathri.Asinh.F32

open Mathri.Log2 (d32)
open Mathri.IR Mathri.F32 FloatLib.Floats

/-! ## The domains -/

private theorem wa_60 : wordAbs32 0x5d800000 = 2 ^ (60 : ℤ) := by unfold wordAbs32; norm_num

private theorem asHDom_spec {x : Binary32} (h : asHDom x = true) :
    ahAsinhCond x ∧ Fin32 x ∧ 1 / 2 ^ 12 ≤ |val x| ∧ |val x| ≤ 2 ^ (60 : ℤ) := by
  have h1 := of_decide_eq_true h
  rw [BitVec.toNat_sub, ax_toNat, show (0x39800000#32).toNat = 0x39800000 from rfl,
    show (0x24000000#32).toNat = 0x24000000 from rfl] at h1
  have hw := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 0 < 2 ^ 31 by norm_num)
  have h3 : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x5d800000 := by omega
  have hf := ah_fin_of_word (x := x) (by omega)
  refine ⟨?_, hf, ah_wa_tiny ▸ ah_word_ge hf (by norm_num) h3.1, (wa_60 ▸ ah_word_lt hf (by norm_num) h3.2).le⟩
  unfold ahAsinhCond
  rw [BitVec.toNat_sub, ah_ax_eq, show (0x39800000#32).toNat = 0x39800000 from rfl,
    show (0x46000000#32).toNat = 0x46000000 from rfl]
  omega

private theorem atHDom_iff (x : Binary32) : AxIn 0x39800000 0x3f800000 x ↔ ahAtanhCond x := by
  have hw := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 0 < 2 ^ 31 by norm_num)
  unfold ahAtanhCond
  rw [BitVec.toNat_sub, ah_ax_eq, show (0x39800000#32).toNat = 0x39800000 from rfl,
    show (0x06000000#32).toNat = 0x06000000 from rfl]
  constructor
  · intro h; have := h.1; have := h.2; omega
  · intro h; constructor <;> omega

private theorem acHDom_iff (x : Binary32) : acHDom x = true ↔ ahAcoshCond x := by
  unfold acHDom ahAcoshCond wordOf; exact decide_eq_true_iff

/-! ## The errors -/

/-- A relative error in ulp. -/
theorem rel_ulp {r F c : ℝ} {p : ℤ} (h : |r - F| ≤ c * |F|) (hc : c ≤ 2 ^ p * 2 ^ (-24 : ℤ)) :
    |r - F| ≤ 2 ^ p * ulp F := by
  have h2 := mul_le_mul_of_nonneg_left (ulp_ge F) (two_zpow_pos p).le
  have h3 := mul_le_mul_of_nonneg_right hc (abs_nonneg F)
  linarith only [h, h2, h3]

theorem ulp_nonneg (v : ℝ) : 0 ≤ ulp v :=
  (mul_nonneg (two_zpow_pos _).le (abs_nonneg v)).trans (ulp_ge v)

private theorem slow_le {f F : ℝ} {N : ℤ} (hN : 0 ≤ N) (h : |f - F| ≤ 2 ^ (0 : ℤ) * ulp F) :
    |f - F| ≤ 2 ^ N * ulp F :=
  h.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hN) (ulp_nonneg F))

/-- **The sign**: an odd `g`, from `|x|`. -/
private theorem odd_ulp {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {x r : Binary32} (hx : Fin32 x) {c : ℝ} {p : ℤ}
    (hc : c ≤ 2 ^ p * 2 ^ (-24 : ℤ)) (hg0 : 0 ≤ g (|val x|)) (hr : Fin32 r) (h : |val r - g (|val x|)| ≤ c * g (|val x|)) :
    Fin32 (sgnOr r (wordOf x)) ∧ |val (sgnOr r (wordOf x)) - g (val x)| ≤ 2 ^ p * ulp (g (val x)) := by
  obtain ⟨hs0, hs1, -, -⟩ := F32.val_word_sign x hx
  rw [sgnOr_eq]
  split_ifs with hs
  · rw [abs_of_nonneg (hs0 hs)] at h hg0
    exact ⟨hr, rel_ulp (by rwa [abs_of_nonneg hg0]) hc⟩
  · rw [abs_of_nonpos (hs1 (by omega)), hodd] at h hg0
    refine ⟨F32.neg_fin hr, rel_ulp ?_ hc⟩
    rw [F32.val_neg hr, abs_of_nonpos (by linarith only [hg0] : g (val x) ≤ 0),
      show -val r - g (val x) = -(val r - -g (val x)) by ring, abs_neg]
    exact h

private theorem hAbs_spec {x : Binary32} (hx : Fin32 x) : Fin32 (hAbs x) ∧ val (hAbs x) = |val x| := by
  rw [show hAbs x = ExecFloat.Binary.abs x from ah_abs_word x]
  exact ⟨abs_fin hx, val_abs hx⟩

/-! ## The functions -/

/-- **`asinhf` on the half-angle kernel.** -/
theorem asHalfFn_spec {H : HalfPoly} {ε : ℝ} {p : ℤ} (hQ : HalfQ H.Q ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 20)
    (h0 : 0 ≤ p) (hp : 101 / 100 * ε + 785 / 100 * hU ≤ 2 ^ p * 2 ^ (-24 : ℤ)) {g : Fn1}
    (hg : AsinhSpec32 g.run 0) (name : String) : AsinhSpec32 (asHalfFn H g name).run p := by
  have hr := asHalfFn_run H g name
  have key := ah_asinh_wrap (fast := (asHalfFn H g name).run) h0 (fun x hx => ?_) hg
  · convert key using 1
    funext x
    by_cases hc : ahAsinhCond x
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc, hr, ite_eq_right (fun h => hc (asHDom_spec h).1)]
  · by_cases hd : asHDom x = true
    · rw [hr, ite_eq_left hd]
      obtain ⟨-, hf, h12, hbig⟩ := asHDom_spec hd
      obtain ⟨fa, va⟩ := hAbs_spec hf
      rw [← va] at h12 hbig
      obtain ⟨f, h⟩ := asHalf_spec hQ hε0 hε fa h12 hbig
      have hF := Real.arsinh_nonneg_iff.2 (le_trans (by norm_num) h12)
      rw [va] at h hF
      exact odd_ulp Real.arsinh_neg hf hp hF f h
    · rw [hr, ite_eq_right hd]
      have := (ah_asinh_cond hx).2
      obtain ⟨f, h⟩ := hg.1 x (ah_fin_of_word this)
      exact ⟨f, slow_le h0 h⟩

/-- **`acoshf` on the half-angle kernel.** -/
theorem acHalfFn_spec {H : HalfPoly} {ε : ℝ} {p : ℤ} (hQ : HalfQ H.Q ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 20)
    (h0 : 0 ≤ p) (hp : 101 / 100 * ε + 785 / 100 * hU ≤ 2 ^ p * 2 ^ (-24 : ℤ)) {g : Fn1}
    (hg : AcoshSpec32 g.run 0) (name : String) : AcoshSpec32 (acHalfFn H g name).run p := by
  have hr := acHalfFn_run H g name
  have key := ah_acosh_wrap (fast := (acHalfFn H g name).run) h0 (fun x hx => ?_) hg
  · convert key using 1
    funext x
    by_cases hc : ahAcoshCond x
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc, hr, ite_eq_right (fun h => hc ((acHDom_iff x).1 h))]
  · obtain ⟨hf, h1⟩ := ah_acosh_val hx
    rw [hr, ite_eq_left ((acHDom_iff x).2 hx)]
    obtain ⟨f, h⟩ := acHalfV_spec hQ hε0 hε hf h1
    exact ⟨f, rel_ulp (by rwa [abs_of_nonneg (Real.arcosh_nonneg (le_trans (by norm_num) h1))]) hp⟩

/-- **`atanhf` on the half-angle kernel.** -/
theorem atHalfFn_spec {H : HalfPoly} {ε : ℝ} {p : ℤ} (hQ : HalfQ H.Q ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 20)
    (h0 : 0 ≤ p) (hp : 101 / 100 * ε + 39 / 10 * hU ≤ 2 ^ p * 2 ^ (-24 : ℤ)) {g : Fn1}
    (hg : AtanhSpec32 g.run 0) (ht : TinyId g) (name : String) : AtanhSpec32 (atHalfFn H g name).run p := by
  have hr := atHalfFn_run H ht name
  have key := ah_atanh_wrap (fast := (atHalfFn H g name).run) h0 (fun x hx => ?_) hg
  · convert key using 1
    funext x
    by_cases hc : ahAtanhCond x
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc, hr, ite_eq_right (fun h => hc ((atHDom_iff x).1 h))]
  · obtain ⟨hf, h12, h24⟩ := ah_atanh_val hx
    have h1 : |val x| < 1 := lt_of_le_of_lt h24 (by norm_num)
    rw [hr, ite_eq_left ((atHDom_iff x).2 hx)]
    obtain ⟨fa, va⟩ := hAbs_spec hf
    rw [← va] at h12 h1
    obtain ⟨f, h⟩ := atHalfT_spec hQ hε0 hε fa h12 h1
    have h00 : 0 ≤ val (hAbs x) := le_trans (by norm_num) h12
    have hF := h00.trans (le_artanh h00 h1)
    rw [va] at h hF
    exact odd_ulp artanh_odd hf hp hF f h

/-! ## The tiny inputs -/

/-- `atanhf_p0`'s program gives `x` on the tiny inputs. -/
theorem fastAtanhf_tiny (T : List (BitVec 64)) (name cold : String) :
    TinyId (coldFn (fastAtanhfFn true T name) cold) := fun x h => by
  rw [coldFn_run, ← Fn1.runM_nearest, fastAtanhfFn_runM]
  unfold atanhfGB
  have ha := ax_toNat x
  rw [ite_eq_left (by rw [ha, show (0x3f800000#32).toNat = 0x3f800000 from rfl]; omega),
    ite_eq_left (by rw [ha, show (0x39800000#32).toNat = 0x39800000 from rfl]; exact h)]

end Mathri.Asinh.F32
