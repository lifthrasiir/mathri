/-
`sinc` in binary64 without FMA (`sdFn`), within an ulp. With `a = |x|` and `(h, l) ≈ sin a`
(`Mathri.NoFma.sinAP`):

    |x| < 2^-26     1
    |x| < 2^400     (h + l)/a, rounded once                                  (`Mathri.Special.Sinc.dqPair`)
    otherwise       ((h + l)/(a·2^-640))·2^-640                              (`Mathri.Special.Sinc.scale_spec`)
    ±∞              +0;  NaN: NaN
-/
module

public import Mathri.Special.Sinc.F64.Quot
public import Mathri.Special.Sinc.Spec
public import Mathri.Special.F64.WideShell
public import Mathri.Special.Sin.F64.NoFma.AbsPair
import Mathri.Special.Sinc.Real
import Mathri.F64.Word
import Mathri.Sin.F64.PHR
import Mathri.F64.Class
import Mathri.F64.EFT

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Sinc.F64

open Mathri.IR Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `2^-640`. -/
def wScale : Nat := 0x17f0000000000000

/-- `sin a/a`, `a = |x|`, in the context `[|x|'s word, x]`. -/
def sdK : Exp [.u64, .f64] .f64 :=
  -- [a, w, x]
  .let_ "a" (.ofBits64 (v# 0))
    (.ite (.ult (v# 1) (.word (0x58f0000000000000#64)))
      (.unpack (sinAPIR (v# 0)) dqPairIR)
      -- [d, a, w, x]
      (.mul64 (.let_ "" (.mul64 (v# 0) (.f64 wScale)) (.unpack (sinAPIR (v# 1)) dqPairIR)) (.f64 wScale)))

/-- The model of `sdK`. -/
def sdKF (w : BitVec 64) : Binary64 :=
  let a := d64 w.toNat
  let r := sinAP a
  if w.toNat < (0x58f0000000000000#64).toNat then dqPair r.1 r.2 a
  else dqPair r.1 r.2 (a * d64 wScale) * d64 wScale

/-- The program. -/
def sdFn (name : String) : Fn1D :=
  ⟨name, shellIR (0x3e50000000000000#64) (0#64) (.f64 0x3ff0000000000000) sdK⟩

theorem sdFn_run (name : String) : (sdFn name).run =
    shellF (0x3e50000000000000#64) (0#64) (fun _ _ => one64) (fun w _ => sdKF w) := by
  refine shellIR_run _ _ _ _ _ _ _ (fun w x => rfl) (fun w x => ?_)
  unfold sdK sdKF
  simp only [Exp.eval, Exp.evalP, sinAPIR_eval, Env.pushT, Env.get, decide_eq_true_eq]
  split_ifs
  · exact dqPairIR_eval _ _ _ _
  · exact congrArg (fun y : Binary64 => y * d64 wScale) (dqPairIR_eval _ _ _ _)

theorem sinc_abs (v : ℝ) : Real.sinc |v| = Real.sinc v := by
  rcases abs_choice v with h | h <;> rw [h]
  exact Real.sinc_neg v

/-- `1` below `2^-26`. -/
theorem small_spec {v : ℝ} (h : |v| < 1 / 2 ^ 26) :
    Fin64 one64 ∧ |val one64 - Real.sinc v| ≤ ulp (Real.sinc v) := by
  obtain ⟨f, e⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  push_cast at e
  refine ⟨f, ?_⟩
  rw [one64, e]
  have h1 := sinc_small (h.le.trans (by norm_num))
  have h2 := mul_self_le_mul_self (abs_nonneg _) h.le
  rw [← sq_abs] at h1
  have h3 := ulp_ge (Real.sinc v)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at h3
  have h4 := (abs_le.1 h1).2
  have h5 := le_abs_self (Real.sinc v)
  norm_num at h1 h2 h3 h4 ⊢
  linarith only [h1, h2, h3, h4, h5]

/-- **The two arms** at a finite `a ≥ 2^-26`. -/
theorem arms {a : Binary64} (fa : Fin64 a) (h : 1 / 2 ^ 26 ≤ val a) :
    (val a < 2 ^ 400 → Fin64 (dqPair (sinAP a).1 (sinAP a).2 a) ∧
      |val (dqPair (sinAP a).1 (sinAP a).2 a) - Real.sinc (val a)| ≤ ulp (Real.sinc (val a))) ∧
    (2 ^ 400 ≤ val a → Fin64 (dqPair (sinAP a).1 (sinAP a).2 (a * d64 wScale) * d64 wScale) ∧
      |val (dqPair (sinAP a).1 (sinAP a).2 (a * d64 wScale) * d64 wScale) - Real.sinc (val a)| ≤
        ulp (Real.sinc (val a))) := by
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h
  obtain ⟨f1, f2, h1, h2, h3⟩ := sinAP_spec fa (le_trans (by norm_num) h)
  replace h1 := h1.trans (mul_le_mul_of_nonneg_right (by norm_num : (41 : ℝ) / 2 ^ 64 ≤ 1 / 2 ^ 57)
    (abs_nonneg _))
  replace h2 := h2.trans (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 10 ≤ 1 / 2 ^ 9)
    (abs_nonneg _))
  have hS1 := Real.abs_sin_le_one (val a)
  have hdef : Real.sinc (val a) = Real.sin (val a) / val a := Real.sinc_of_ne_zero a0.ne'
  have hS0 : Real.sin (val a) ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) h3)
  have hS : 1 / 2 ^ 64 ≤ |Real.sin (val a)| := le_trans (by norm_num) h3
  have hS2 : |Real.sin (val a)| ≤ 2 ^ 10 := hS1.trans (by norm_num)
  rw [hdef]
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · obtain ⟨f, z, ez, hz⟩ := dqPair_spec f1 f2 fa hS hS2 h1 h2
      (le_trans (by norm_num) h) hlt.le
    refine ⟨f, ?_⟩
    rw [ez]
    refine faithful (hz.trans ?_)
    have h4 := ulp_ge (Real.sin (val a) / val a)
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at h4
    have h5 := abs_nonneg (Real.sin (val a) / val a)
    linarith only [h4, h5]
  · obtain ⟨fk, ek⟩ := of_decodes (w := wScale) (q := 1 / 2 ^ 640) (by decide +kernel)
    push_cast at ek
    have ek' : val (d64 wScale) = 2 ^ (-640 : ℤ) := by
      rw [ek, zpow_neg, one_div]; norm_cast
    have hκ := two_zpow_pos (-640)
    have hκ1 : (2 : ℝ) ^ (-640 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    have aM : val a < 2 ^ (1024 : ℤ) := (le_abs_self _).trans_lt (Mathri.Sin.abs_val_lt_1024 fa)
    have dM : val a * 2 ^ (-640 : ℤ) < 2 ^ 400 := by
      calc val a * 2 ^ (-640 : ℤ) < 2 ^ (1024 : ℤ) * 2 ^ (-640 : ℤ) := by gcongr
        _ = 2 ^ (384 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
        _ ≤ 2 ^ (400 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ = 2 ^ 400 := by norm_cast
    have dm : 1 / 2 ^ 240 ≤ val a * 2 ^ (-640 : ℤ) := by
      calc (1 : ℝ) / 2 ^ 240 = 2 ^ 400 * 2 ^ (-640 : ℤ) := by
            rw [← zpow_natCast 2 400, ← zpow_add₀ (by norm_num)]; norm_num
        _ ≤ val a * 2 ^ (-640 : ℤ) := by gcongr
    have fd : Fin64 (a * d64 wScale) := mul_fin fa fk (by
      rw [ek', abs_of_pos (mul_pos a0 hκ)]
      exact dM.le.trans ((pow_le_pow_right₀ (by norm_num) (by norm_num : 400 ≤ 1023)).trans
        (le_of_eq (by norm_cast))))
    have vd : val (a * d64 wScale) = val a * 2 ^ (-640 : ℤ) := by
      rw [mul_exact fd ?_, ek']
      rw [ek']
      obtain ⟨m, e, hv, hm, -⟩ := onGrid_val fa
      refine ⟨m, e + -640, by rw [hv, zpow_add₀ (by norm_num)]; ring, hm, ?_⟩
      by_contra hcc
      have k1 : e ≤ 0 := by omega
      have k2 : |(m : ℝ)| ≤ 2 ^ 53 := by exact_mod_cast hm.le
      have k3 : (2 : ℝ) ^ e ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) k1
      have k4 : val a ≤ 2 ^ 53 := by
        rw [hv]
        calc (m : ℝ) * 2 ^ e ≤ |(m : ℝ)| * 2 ^ e := by gcongr; exact le_abs_self _
          _ ≤ 2 ^ 53 * 1 := by gcongr
          _ = 2 ^ 53 := by ring
      have k5 : (2 : ℝ) ^ 53 < 2 ^ 400 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
      linarith only [hge, k4, k5]
    obtain ⟨f, z, ez, hz⟩ := dqPair_spec f1 f2 fd hS hS2 h1 h2 (by rw [vd]; exact dm)
      (by rw [vd]; exact dM.le)
    set y := dqPair (sinAP a).1 (sinAP a).2 (a * d64 wScale)
    have eV : Real.sin (val a) / val a =
        Real.sin (val a) / val (a * d64 wScale) * 2 ^ (-640 : ℤ) := by
      rw [vd]; field_simp
    have hV0 : Real.sin (val a) / val (a * d64 wScale) ≠ 0 :=
      div_ne_zero hS0 (by rw [vd]; exact (mul_pos a0 hκ).ne')
    have fy : Fin64 (y * d64 wScale) := mul_fin f fk (by
      have k1 := Mathri.Sin.abs_val_lt_1024 f
      rw [ek', abs_mul, abs_of_pos hκ]
      calc |val y| * 2 ^ (-640 : ℤ) ≤ 2 ^ (1024 : ℤ) * 2 ^ (-640 : ℤ) := by gcongr
        _ = 2 ^ (384 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
        _ ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    refine ⟨fy, ?_⟩
    rw [mul_val fy, ek', ez, eV]
    exact scale_spec hV0 hz

/-- **The kernel** for `|x| ≥ 2^-26`. -/
theorem main_spec {x : Binary64} (hx : Fin64 x) (h : 1 / 2 ^ 26 ≤ |val x|) :
    Fin64 (sdKF (bits64 x &&& 0x7fffffffffffffff#64)) ∧
      |val (sdKF (bits64 x &&& 0x7fffffffffffffff#64)) - Real.sinc (val x)| ≤ ulp (Real.sinc (val x)) := by
  have hn := word_normal (le_trans (by norm_num) h)
  obtain ⟨fa, -, e1, e3⟩ := sp64_abs hx hn
  rw [← e3] at e1
  have eC : (0x58f0000000000000#64).toNat = 0x58f0000000000000 := rfl
  have eW : wordAbs 0x58f0000000000000 = 2 ^ 400 := by
    unfold wordAbs
    rw [show ((2 ^ 52 + 0x58f0000000000000 % 2 ^ 52 : ℕ) : ℝ) = 2 ^ 52 by norm_num,
      show (((0x58f0000000000000 / 2 ^ 52 : ℕ) : ℤ) - 1075) = 348 by norm_num]
    norm_num
  obtain ⟨l1, l2⟩ := arms fa (by rw [e1]; exact h)
  rw [e1, sinc_abs] at l1 l2
  unfold sdKF
  dsimp only
  by_cases hc : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x58f0000000000000#64).toNat
  · rw [ite_eq_left hc]
    rw [word64_abs_toNat, eC] at hc
    exact l1 (by rw [← eW]; exact (word_cmp hx (c := 0x58f0000000000000) (by norm_num)).1 hc)
  · rw [ite_eq_right hc]
    rw [word64_abs_toNat, eC] at hc
    exact l2 (by rw [← eW]; exact word_ge hx (c := 0x58f0000000000000) (by norm_num) hc)

/-- **`sinc` within an ulp** on every finite input, without FMA. -/
theorem sdFn_spec (name : String) : SincSpec64 (sdFn name).run 0 := by
  have eT : (0x3e50000000000000#64).toNat = 0x3e50000000000000 := rfl
  have eW : wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 := by unfold wordAbs; norm_num
  rw [sdFn_run]
  refine ⟨fun x hx => ?_, fun x hx h0 => ?_, shellF_inf.1, shellF_inf.2, fun x hx => shellF_nan hx⟩
  · rw [zpow_zero, one_mul]
    by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000
    · rw [shellF_small hx (by rw [eT]; exact h)]
      have h1 := (word_cmp hx (c := 0x3e50000000000000) (by norm_num)).1 h
      rw [eW] at h1
      exact small_spec h1
    · rw [shellF_fin hx (by rw [eT]; exact h)]
      have h1 := word_ge hx (c := 0x3e50000000000000) (by norm_num) h
      rw [eW] at h1
      exact main_spec hx h1
  · exact shellF_small hx (by rw [sp64_zero hx h0, eT]; norm_num)

end Mathri.Special.Sinc.F64
