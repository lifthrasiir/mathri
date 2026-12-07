/-
The faithful binary64 `tan`: `tan x = sin x / cos x`, both from the fast kernel of the correctly
rounded `sin` (`c64FKP`, a double-double within `37·2^-69` relative), the cosine at the table entry
`k + 64` as for `cos`, and their quotient as a double-double (`tanQ`), rounded once. As a Lean model
of the program (the `sin` family's dispatch, `d1SinG`, with the kernel `tanKer`):

    ux = bits(x); ax = ux & 0x7fff…
    ax not finite        → NaN
    |x| < 2^-26          → x                                        (`tan_tiny`)
    |x| < 2^30           → tanKer(k, rh, rl) of Cody–Waite
    otherwise            → ±tanKer(k, rh, rl) of Payne–Hanek on |x|  (`tan` is odd)

`|sin x| ≥ 2^-61` (`d1_sin_lower`) and `|cos x| ≥ 2^-61` (`d1_cos_lower`) bound the quotient's
error relative to `tan x`: `q + ql` is within `2^-61·|tan x|` (`tq_spec`), so `RN(q + ql)` is
within one ulp.
-/
import Mathri.Tan.Quot
import Mathri.Tan.Spec
import Mathri.Cos.F64.Fn
import Mathri.Sin.F64.CR.FastKernelIR

namespace Mathri.Tan

open Mathri.Sin Mathri.Cos Mathri.IR Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Tiny inputs -/

/-- `tan x` is within `(7/20)·|x|³` of `x`, and `cos x ≥ 1/2`, for `|x| ≤ 2^-12`. -/
theorem tan_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2 ^ 12) :
    |Real.tan x - x| ≤ 7 / 20 * |x| ^ 3 ∧ 1 / 2 ≤ Real.cos x := by
  have ha := abs_nonneg x
  have h1 : |x| ≤ 1 := hx.trans (by norm_num)
  have hs := Real.sin_bound h1
  have hc := Real.cos_bound h1
  have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have h2 : |x| ^ 2 ≤ 1 / 2 ^ 24 := by
    have := mul_le_mul hx hx ha (by positivity); nlinarith
  have h4 : |x| ^ 4 ≤ 1 / 2 ^ 12 * |x| ^ 3 := by
    have : |x| ^ 4 = |x| * |x| ^ 3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hx (by positivity)
  have h5 : |x| ^ 5 ≤ 1 / 2 ^ 24 * |x| ^ 3 := by
    have : |x| ^ 5 = |x| ^ 2 * |x| ^ 3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hc2 : 1 / 2 ≤ Real.cos x := by
    have := abs_le.1 hc
    have : |x| ^ 4 ≤ 1 := by nlinarith
    nlinarith
  refine ⟨?_, hc2⟩
  have hc0 : 0 < Real.cos x := by linarith
  -- `sin x - x·cos x = x³/3 + (sin error) - x·(cos error)`
  have e : Real.sin x - x * Real.cos x = x ^ 3 / 3 + (Real.sin x - (x - x ^ 3 / 6)) -
      x * (Real.cos x - (1 - x ^ 2 / 2)) := by ring
  have hn : |Real.sin x - x * Real.cos x| ≤ (1 / 3 + 1 / 2 ^ 15) * |x| ^ 3 := by
    rw [e]
    have a1 := abs_sub (x ^ 3 / 3 + (Real.sin x - (x - x ^ 3 / 6))) (x * (Real.cos x - (1 - x ^ 2 / 2)))
    have a2 := abs_add_le (x ^ 3 / 3) (Real.sin x - (x - x ^ 3 / 6))
    have a3 : |x ^ 3 / 3| = |x| ^ 3 / 3 := by
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have a4 : |x * (Real.cos x - (1 - x ^ 2 / 2))| ≤ |x| * (|x| ^ 4 * (5 / 96)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hc ha
    have a5 : |x| * (|x| ^ 4 * (5 / 96)) = 5 / 96 * |x| ^ 5 := by ring
    nlinarith
  have et : Real.tan x - x = (Real.sin x - x * Real.cos x) / Real.cos x := by
    rw [Real.tan_eq_sin_div_cos]; field_simp
  rw [et, abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
  have : 0 ≤ |x| ^ 3 := by positivity
  have hcx : 1 - 1 / 2 ^ 24 ≤ Real.cos x := by
    have := abs_le.1 hc
    nlinarith
  nlinarith

/-- `x` is within one ulp of `tan x`, for `|x| < 2^-26`. -/
theorem tan_tiny {x : ℝ} (hx : |x| < 1 / 2 ^ 26) : |x - Real.tan x| ≤ ulp (Real.tan x) := by
  obtain ⟨ht, -⟩ := tan_sub_le (hx.le.trans (by norm_num))
  have ha := abs_nonneg x
  have h2 : |x| ^ 2 ≤ 1 / 2 ^ 52 := by
    have := mul_le_mul hx.le hx.le ha (by positivity); nlinarith
  have h3 : |x| ^ 3 ≤ 1 / 2 ^ 52 * |x| := by
    have : |x| ^ 3 = |x| ^ 2 * |x| := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h2 ha
  have hlo : |x| - 7 / 20 * |x| ^ 3 ≤ |Real.tan x| := by
    have := abs_sub_abs_le_abs_sub x (Real.tan x)
    rw [abs_sub_comm] at ht
    linarith
  have hu := ulp_ge (Real.tan x)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  rw [abs_sub_comm]
  nlinarith

/-! ## The kernel -/

/-- **A `tan` kernel's promise**: at the index `i ≡ K (mod 256)`, from a reduction as precise as
the correctly rounded fast path asks (`C64CWOK`, `d1PH_spec`), a finite result within `2^p` ulps of
`tan x`, when `|sin x|` and `|cos x|` are at least `2^-61`. -/
def TanKerOK (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  ∀ {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {x : ℝ}, (i.toNat : ℤ) % 256 = K % 256 →
    Fin64 rh → Fin64 rl → |val rh| ≤ 1 / 80 → |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76 →
    (val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) → |x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) →
    |val rh + val rl - (x - K * Real.pi / 128)| ≤ 1 / 2 ^ 102 * |x - K * Real.pi / 128| + 1 / 2 ^ 128 →
    1 / 2 ^ 61 ≤ |Real.sin x| → 1 / 2 ^ 61 ≤ |Real.cos x| →
    Fin64 (ker i rh rl) ∧ |val (ker i rh rl) - Real.tan x| ≤ 2 ^ p * ulp (Real.tan x)

/-- The quotient of a pair kernel at `i` and `i + 64`, before its final rounding. -/
def tanPair (kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64) (i : BitVec 32)
    (rh rl : Binary64) : Binary64 × Binary64 :=
  tanQ (kp i rh rl).1 (kp i rh rl).2 (kp (i + 64#32) rh rl).1 (kp (i + 64#32) rh rl).2

set_option maxRecDepth 10000 in
/-- **The quotient of the pair kernel is within `2^-61·|tan x|`.** -/
theorem tanPair_spec {kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64}
    (hk : C64KerPOK kp) {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {x : ℝ}
    (hi : (i.toNat : ℤ) % 256 = K % 256) (frh : Fin64 rh) (frl : Fin64 rl) (hh : |val rh| ≤ 1 / 80)
    (hl : |val rl| ≤ 1 / 2 ^ 51 * |val rh| + 1 / 2 ^ 76) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hr : |x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hred : |val rh + val rl - (x - K * Real.pi / 128)| ≤
      1 / 2 ^ 102 * |x - K * Real.pi / 128| + 1 / 2 ^ 128)
    (hS : 1 / 2 ^ 61 ≤ |Real.sin x|) (hC : 1 / 2 ^ 61 ≤ |Real.cos x|) :
    Fin64 (tanPair kp i rh rl).1 ∧ Fin64 (tanPair kp i rh rl).2 ∧
      |val (tanPair kp i rh rl).1 + val (tanPair kp i rh rl).2 - Real.tan x| ≤
        1 / 2 ^ 61 * |Real.tan x| ∧
      |val (tanPair kp i rh rl).2| ≤ 1 / 2 ^ 10 * |Real.tan x| := by
  obtain ⟨fs1, fs2, es, ls⟩ := hk (X := x) (r := x - K * Real.pi / 128) hi frh frl hh hl hrh0
    (by congr 1; ring) hr hred hS
  have hS' : 1 / 2 ^ 61 ≤ |Real.sin (x + Real.pi / 2)| := by rwa [Real.sin_add_pi_div_two]
  obtain ⟨fc1, fc2, ec, lc⟩ := hk (X := x + Real.pi / 2) (r := x - K * Real.pi / 128)
    (idx_add64 hi) frh frl hh hl hrh0 (by congr 1; push_cast; ring) hr hred hS'
  rw [Real.sin_add_pi_div_two] at ec lc
  rw [Real.tan_eq_sin_div_cos]
  exact tq_spec fs1 fs2 fc1 fc2 hS (Real.abs_sin_le_one x) hC (Real.abs_cos_le_one x) es ls ec lc

/-- The faithful kernel: `RN(q + ql)`. -/
def tanKer (kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64) (i : BitVec 32)
    (rh rl : Binary64) : Binary64 :=
  (tanPair kp i rh rl).1 + (tanPair kp i rh rl).2

set_option maxRecDepth 10000 in
/-- **The faithful kernel is within one ulp.** -/
theorem tanKer_ok {kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64}
    (hk : C64KerPOK kp) : TanKerOK (tanKer kp) 0 := by
  intro i K rh rl x hi frh frl hh hl hrh0 hr hred hS hC
  obtain ⟨f1, f2, e, -⟩ := tanPair_spec hk hi frh frl hh hl hrh0 hr hred hS hC
  set q := (tanPair kp i rh rl).1
  set ql := (tanPair kp i rh rl).2
  have hT : |Real.tan x| ≤ 2 ^ 61 := by
    rw [Real.tan_eq_sin_div_cos, abs_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hC)]
    have := Real.abs_sin_le_one x
    calc |Real.sin x| ≤ 1 := this
      _ = 2 ^ 61 * (1 / 2 ^ 61) := by norm_num
      _ ≤ 2 ^ 61 * |Real.cos x| := by gcongr
  have hz : |val q + val ql| ≤ 2 ^ 62 := by
    have := abs_sub_abs_le_abs_sub (val q + val ql) (Real.tan x); nlinarith
  have fs : Fin64 (q + ql) := add_fin f1 f2 (hz.trans (by norm_num))
  unfold tanKer
  refine ⟨fs, ?_⟩
  rw [add_val fs, zpow_zero, one_mul]
  refine faithful (e.trans ?_)
  have := half_ulp64 (Real.tan x)
  have : 1 / 2 ^ 61 * |Real.tan x| ≤ 1 / 2 ^ 54 * |Real.tan x| :=
    mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  linarith

/-! ## The dispatch -/

set_option maxRecDepth 10000 in
/-- **The model is a `tan` within `2^p` ulps** for every `tan` kernel within `2^p` ulps, from the
correctly rounded fast path's reductions. -/
theorem tanG_spec {cw : Binary64 → Binary64 × Binary64 × Binary64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} (hcw : C64CWOK cw)
    (hk : TanKerOK ker p) (hp : 0 ≤ p) : TanSpec64 (d1SinG cw ker) p := by
  have hp1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
  have hax : ∀ x : Binary64, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    intro x
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by norm_num)]
  have hux : ∀ x : Binary64, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat =
      ExecFloat.Binary.toNatBits x := fun x => by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  have c1 : (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 := rfl
  have c2 : (0x3e50000000000000#64).toNat = 997 * 2 ^ 52 := rfl
  have c3 : (0x41d0000000000000#64).toNat = 1053 * 2 ^ 52 := rfl
  have c4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have e26 : (2 : ℝ) ^ ((997 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 26 := by norm_num
  have e30 : (2 : ℝ) ^ ((1053 : ℕ) - 1023 : ℤ) = 2 ^ 30 := by norm_num
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have hfw := (fin_iff_word64 x).1 hx
    have hw := toNatBits_lt64 x
    unfold d1SinG
    have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by omega
    rw [hax, c1, c2, c3, hux, c4]
    simp only [hf1, ↓reduceIte]
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52
    · -- tiny
      simp only [ht, ↓reduceIte]
      have := abs_lt_of_word hx (T := 997) (by norm_num) (by omega)
      rw [e26] at this
      have ht := tan_tiny this
      have hu : 0 ≤ ulp (Real.tan (val x)) := (abs_nonneg _).trans ht
      exact ⟨hx, ht.trans (le_mul_of_one_le_left hu hp1)⟩
    simp only [ht, ↓reduceIte]
    have hlo := (le_abs_of_word hx (T := 997) (by norm_num) (by omega)).1
    rw [e26] at hlo
    have hS := d1_sin_lower (onGrid_val hx) hlo (abs_val_lt_1024 hx)
    have hC := d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
    by_cases hc : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1053 * 2 ^ 52
    · -- Cody–Waite
      simp only [hc, ↓reduceIte]
      have hhi := abs_lt_of_word hx (T := 1053) (by norm_num) (by omega)
      rw [e30] at hhi
      obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := hcw hx (le_trans (by norm_num) hlo) hhi
      refine hk (K := K) ?_ frh frl hh hl hrh0 hr hred hS hC
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have := toNatBits_lt64 (cw x).1
      omega
    -- Payne–Hanek
    simp only [hc, ↓reduceIte]
    obtain ⟨hlo30, hpos, hneg⟩ := le_abs_of_word hx (T := 1053) (by norm_num) (by omega)
    rw [e30] at hlo30
    obtain ⟨K, hidx, frh, frl, hr, hh, hl, hrh0, hred⟩ := d1PH_spec hx hlo30
    have hS' : 1 / 2 ^ 61 ≤ |Real.sin (|val x|)| := by
      rcases abs_choice (val x) with h | h <;> rw [h]
      · exact hS
      · rw [Real.sin_neg, abs_neg]; exact hS
    have hC' : 1 / 2 ^ 61 ≤ |Real.cos (|val x|)| := by rwa [Real.cos_abs]
    obtain ⟨hf, he⟩ := hk hidx frh frl hh hl hrh0 (x := |val x|) hr hred hS' hC'
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · simp only [hs, ↓reduceIte]
      rw [abs_of_nonneg (hpos hs)] at he
      exact ⟨hf, he⟩
    · simp only [hs, ↓reduceIte]
      have hn : |val x| = -val x := abs_of_nonpos (hneg (by omega))
      rw [hn, Real.tan_neg] at he
      refine ⟨neg_fin hf, ?_⟩
      rw [val_neg hf, ← ulp_neg, show -val (ker (d1PHR x).1 (d1PHR x).2.1 (d1PHR x).2.2) -
        Real.tan (val x) = -(val (ker (d1PHR x).1 (d1PHR x).2.1 (d1PHR x).2.2) -
          -Real.tan (val x)) by ring, abs_neg]
      exact he
  · -- NaN and infinities
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
      by_contra h; exact hx ((fin_iff_word64 x).2 h)
    unfold d1SinG
    have hf1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      have := toNatBits_lt64 x; omega
    rw [hax, c1]
    simp only [hf1, ↓reduceIte]
    decide
  · -- zeros
    unfold d1SinG
    have hfw := (fin_iff_word64 x).1 hx
    have ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52 := by
      by_contra hc
      have := (le_abs_of_word hx (T := 997) (by norm_num) (by omega)).1
      rw [h0, abs_zero] at this
      have : (0 : ℝ) < 2 ^ ((997 : ℕ) - 1023 : ℤ) := two_zpow_pos _
      linarith
    have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
      have := toNatBits_lt64 x; omega
    rw [hax, c1, c2]
    simp only [hf1, ht, ↓reduceIte]

/-! ## The program -/

/-- The faithful kernel as a program, in the context `[rl, rh, i, …]`:

    (sh, sl) = pair(i, rh, rl); (ch, cl) = pair(i + 64, rh, rl)
    q = sh / ch; t = fma(-q, ch, sh); t2 = fma(-q, cl, t + sl)
    q + t2 / (ch + cl) -/
def tanKerIR (ws : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  -- [sl, sh, rl, rh, i]
  .unpack (.call (ps := [.u32, .f64, .f64]) "sin_cr_pair" .hot (c64FKPIR ws (Γ := []))
    (.tcons (.var (.succ (.succ .zero))) (.tcons (.var (.succ .zero)) (.tcons (.var .zero) .tnil))))
  -- [cl, ch, sl, sh, rl, rh, i]
  (.unpack (Γ := .f64 :: .f64 :: .f64 :: .f64 :: .u32 :: Γ)
    (.call (ps := [.u32, .f64, .f64]) "sin_cr_pair" .hot (c64FKPIR ws (Γ := []))
      (.tcons (.iadd (.var (.succ (.succ (.succ (.succ .zero))))) (.word 64#32))
        (.tcons (.var (.succ (.succ (.succ .zero)))) (.tcons (.var (.succ (.succ .zero))) .tnil))))
  -- q: [q, cl, ch, sl, sh, …]
  (.let_ (.div64 (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero)))
  -- t: [t, q, cl, ch, sl, sh, …]
  (.let_ (.fma64 (.neg64 (.var .zero)) (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ (.succ .zero))))))
  -- t2: [t2, t, q, cl, ch, sl, sh, …]
  (.let_ (.fma64 (.neg64 (.var (.succ .zero))) (.var (.succ (.succ .zero)))
      (.add64 (.var .zero) (.var (.succ (.succ (.succ (.succ .zero)))))))
    (.add64 (.var (.succ (.succ .zero)))
      (.div64 (.var .zero) (.add64 (.var (.succ (.succ (.succ (.succ .zero)))))
        (.var (.succ (.succ (.succ .zero)))))))))))

set_option maxRecDepth 10000 in
theorem tanKerIR_eval (ws : List (BitVec 64)) : D1KerIR (tanKerIR ws) (tanKer (c64FKP ws)) := by
  intro Γ i rh rl ρ
  simp only [tanKerIR, Exp.evalP, Env.get, Env.pushT, tanKer, tanPair, tanQ]
  rfl

/-- The faithful `tan` on a table: the `sin` family's program with the kernel `tanKerIR`, printed
once as the C function `tan_p0_kernel`. -/
def tanFn (name : String) (ws : List (BitVec 64)) : Fn1D :=
  d1Fn name (d1CWIR (kerCall "tan_p0_kernel" (tanKerIR ws))) (kerCall "tan_p0_kernel" (tanKerIR ws))

/-- **The faithful binary64 `tan`.** -/
theorem tanFn_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (name : String) :
    TanSpec64 (tanFn name T.ws).run 0 := by
  have hk : D1KerIR (kerCall "tan_p0_kernel" (tanKerIR T.ws)) (tanKer (c64FKP T.ws)) :=
    kerCall_eval _ (tanKerIR_eval T.ws)
  have e : (tanFn name T.ws).run = d1SinG d1CWF (tanKer (c64FKP T.ws)) :=
    funext (d1Fn_run (d1CWIR_eval hk) hk name)
  rw [e]
  exact tanG_spec c64CW_ok (tanKer_ok (c64FKP_ok hok hcr)) le_rfl

end Mathri.Tan
