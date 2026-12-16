/-
The binary64 `cosh_p2` (`Mathri.Sinh.h2CoshFn`) is within 4 ulp (`h2CoshFn_spec`).

On `0 ≤ a < 26` the kernel (`h2Ker_spec`) gives `tp·(1 + pp) ≈ e^a/2` and `tm·(1 + pm) ≈ e^-a/2`,
each within `(65/64)·2^-53` relatively, with `tm ≤ tp`. Fast2Sum makes `S + Sl = tp + tm` exactly,
and `y = S + fma(tp, pp, fma(tm, pm, Sl))` adds the rest with two roundings of terms below
`0.003·cosh a` and a last rounding of the sum: about `2.02·2^-53` relatively in all, so within
3 ulp (`h2Ch_real`, `h2Ch_spec`). Elsewhere the shell runs `f0`, `p0` in practice, whose 1 ulp is
within 4; the word of `|x|` sends every non-finite input there (`h2CoshG_spec`).
-/
module

public import Mathri.Sinh.F64.P2.Kernel
public import Mathri.Sinh.Spec
public import Mathri.Sinh.F64.P2.Odd
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.FastSum
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The path -/

set_option maxHeartbeats 1000000 in
/-- The roundings of the path, on real numbers: each hypothesis is one operation. -/
private theorem h2Ch_real {A B P M S Sl I O y Ep Em : ℝ} (hB0 : 0 < B) (hBA : B ≤ A)
    (hP : |P| ≤ 1 / 700) (hM : |M| ≤ 1 / 700)
    (hEp : |A * (1 + P) - Ep| ≤ 65 / 64 / 2 ^ 53 * Ep)
    (hEm : |B * (1 + M) - Em| ≤ 65 / 64 / 2 ^ 53 * Em) (hE1 : 1 ≤ Ep + Em)
    (eS : |S - (A + B)| ≤ 1 / 9007199254740992 * |A + B| + 1 / 2 ^ 200) (hSl : Sl = A + B - S)
    (eI : |I - (B * M + Sl)| ≤ 1 / 9007199254740992 * |B * M + Sl| + 1 / 2 ^ 200)
    (eO : |O - (A * P + I)| ≤ 1 / 9007199254740992 * |A * P + I| + 1 / 2 ^ 200)
    (ey : |y - (S + O)| ≤ 1 / 9007199254740992 * |S + O| + 1 / 2 ^ 200) :
    |y - (Ep + Em)| ≤ 3 / 2 ^ 53 * (Ep + Em) := by
  have hA0 : 0 < A := lt_of_lt_of_le hB0 hBA
  have hAP : |A * P| ≤ A / 700 := by
    rw [abs_mul, abs_of_pos hA0]; nlinarith only [hP, hA0]
  have hBM : |B * M| ≤ B / 700 := by
    rw [abs_mul, abs_of_pos hB0]; nlinarith only [hM, hB0]
  -- A + B against Ep + Em
  have hA1 : A * 699 / 700 ≤ A * (1 + P) := by
    have := (abs_le.1 hAP).1; linarith only [this]
  have hB1 : B * 699 / 700 ≤ B * (1 + M) := by
    have := (abs_le.1 hBM).1; linarith only [this]
  have hAB : A + B ≤ 10016 / 10000 * (Ep + Em) := by
    have := (abs_le.1 hEp).2; have := (abs_le.1 hEm).2
    linarith
  have hEp0 : 0 ≤ Ep := by
    have := abs_nonneg (A * (1 + P) - Ep); nlinarith only [this, hEp]
  have hEm0 : 0 ≤ Em := by
    have := abs_nonneg (B * (1 + M) - Em); nlinarith only [this, hEm]
  rw [abs_of_pos (by linarith only [hA0, hB0] : 0 < A + B)] at eS
  have hSl' : |Sl| ≤ (A + B) / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [hSl, abs_sub_comm]; linarith only [eS]
  -- I
  have hX1 : |B * M + Sl| ≤ B / 700 + ((A + B) / 2 ^ 53 + 1 / 2 ^ 200) :=
    (abs_add_le _ _).trans (add_le_add hBM hSl')
  have hI : |I| ≤ |B * M + Sl| + (1 / 9007199254740992 * |B * M + Sl| + 1 / 2 ^ 200) := by
    have := abs_le_of_sub eI; linarith only [this]
  -- O
  have hX2 : |A * P + I| ≤ A / 700 + |I| := (abs_add_le _ _).trans (add_le_add hAP le_rfl)
  -- the sum
  have e1 : S + O - (A * (1 + P) + B * (1 + M)) = (I - (B * M + Sl)) + (O - (A * P + I)) := by
    rw [hSl]; ring
  have e2 : A * (1 + P) + B * (1 + M) - (Ep + Em) = (A * (1 + P) - Ep) + (B * (1 + M) - Em) := by
    ring
  have hY := (abs_add_le (A * (1 + P) - Ep) (B * (1 + M) - Em))
  rw [← e2] at hY
  have hD := abs_add_le (I - (B * M + Sl)) (O - (A * P + I))
  rw [← e1] at hD
  have hSO : |S + O| ≤ |A * (1 + P) + B * (1 + M) - (Ep + Em)| + (Ep + Em) +
      |S + O - (A * (1 + P) + B * (1 + M))| := by
    have := abs_add_le (S + O - (A * (1 + P) + B * (1 + M)))
      (A * (1 + P) + B * (1 + M) - (Ep + Em))
    have e3 : S + O - (A * (1 + P) + B * (1 + M)) + (A * (1 + P) + B * (1 + M) - (Ep + Em)) +
        (Ep + Em) = S + O := by ring
    have := abs_add_le (S + O - (A * (1 + P) + B * (1 + M)) +
      (A * (1 + P) + B * (1 + M) - (Ep + Em))) (Ep + Em)
    rw [e3, abs_of_nonneg (by linarith only [hEp0, hEm0] : 0 ≤ Ep + Em)] at this
    linarith
  have e4 : y - (Ep + Em) = (y - (S + O)) + (S + O - (A * (1 + P) + B * (1 + M))) +
      (A * (1 + P) + B * (1 + M) - (Ep + Em)) := by ring
  rw [e4]
  have h5 := abs_add_le ((y - (S + O)) + (S + O - (A * (1 + P) + B * (1 + M))))
    (A * (1 + P) + B * (1 + M) - (Ep + Em))
  have h6 := abs_add_le (y - (S + O)) (S + O - (A * (1 + P) + B * (1 + M)))
  linarith only [hEp, hEm, hE1, eI, eO, ey, hA0, hAB, hX1, hI, hX2, hY, hD, hSO, h5, h6]

set_option maxHeartbeats 1000000 in
/-- **The path** on finite `0 ≤ a < 26`: within 3 ulp of `cosh a`. -/
theorem h2Ch_spec {W : H2Words} {inv : ℚ} {M : ℕ} {l2l c3 c4 c5 : ℚ}
    (hI : H2KerInst W inv M l2l c3 c4 c5) {a : Binary64} (ha : Fin64 a) (ha0 : 0 ≤ val a)
    (ha1 : val a < 26) :
    Fin64 (h2ChF W a) ∧ |val (h2ChF W a) - Real.cosh (val a)| ≤ 3 * ulp (Real.cosh (val a)) := by
  obtain ⟨ftp, ftm, fpp, fpm, tm0, tmp, tpb, -, app, apm, kp, km⟩ := h2Ker_spec hI ha ha0 ha1
  set r := h2KerF W a with hr
  set tp := r.1
  set tm := r.2.1
  set pp := r.2.2.1
  set pq := r.2.2.2
  have atp : |val tp| ≤ 2 ^ 37 := by rw [abs_of_pos (by linarith only [tm0, tmp])]; exact tpb
  have atm : |val tm| ≤ 2 ^ 37 := by rw [abs_of_pos tm0]; linarith only [tmp, tpb]
  obtain ⟨fS, vS⟩ := add_ok ftp ftm ((abs_add_le _ _).trans (by linarith only [atp, atm]))
  obtain ⟨-, eS, -⟩ := rn_add ftp ftm atp atm (by norm_num)
  obtain ⟨fSl, vSl⟩ := f2s ftp ftm fS vS tm0.le (Or.inl tmp) (by linarith only [tpb])
    (by linarith only [tmp, tpb])
  set S := tp + tm
  set Sl := tm - (S - tp)
  have aSl : |val Sl| ≤ 1 := by
    rw [vSl, show val tp + val tm - val S = -(val S - (val tp + val tm)) by ring, abs_neg]
    have := weaken_η eS
    have h2 : |val tp + val tm| ≤ 2 ^ 38 := (abs_add_le _ _).trans (by linarith only [atp, atm])
    linarith only [this, h2]
  obtain ⟨fI, eI, aI⟩ := rn_fma ftm fpm fSl atm apm aSl (by norm_num)
  set I := ExecFloat.Binary.fma tm pq Sl
  have aI' : |val I| ≤ 2 ^ 37 := aI.trans (by norm_num)
  obtain ⟨fO, eO, aO⟩ := rn_fma ftp fpp fI atp app aI' (by norm_num)
  set O := ExecFloat.Binary.fma tp pp I
  have aS : |val S| ≤ 2 ^ 40 := by
    obtain ⟨-, -, h⟩ := rn_add ftp ftm atp atm (by norm_num); linarith only [h]
  have aO' : |val O| ≤ 2 ^ 40 := aO.trans (by norm_num)
  obtain ⟨fy, ey, -⟩ := rn_add fS fO aS aO' (by norm_num)
  have hy : h2ChF W a = S + O := rfl
  rw [hy]
  have hc : Real.cosh (val a) = Real.exp (val a) / 2 + Real.exp (-val a) / 2 := by
    rw [Real.cosh_eq]; ring
  have hc1 : 1 ≤ Real.exp (val a) / 2 + Real.exp (-val a) / 2 := by
    rw [← hc]; exact Real.one_le_cosh _
  have h := h2Ch_real tm0 tmp app apm kp km hc1 (weaken_η eS) (by rw [vSl]) (weaken_η eI)
    (weaken_η eO) (weaken_η ey)
  refine ⟨fy, ?_⟩
  rw [hc]
  have hu := ulp_ge (Real.exp (val a) / 2 + Real.exp (-val a) / 2)
  rw [abs_of_pos (by linarith only [hc1])] at hu
  have : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  rw [this] at hu
  linarith only [h, hu]

/-! ## The shell -/

theorem h2_w26 : w26B.toNat = 0x403a000000000000 := rfl
theorem h2_wordAbs26 : wordAbs 0x403a000000000000 = 26 := by unfold wordAbs; norm_num

set_option maxRecDepth 100000 in
/-- **The shell**: the path within 4 ulp on finite `0 ≤ a < 26`, and `f0` faithful, make `cosh`
within 4 ulp. -/
theorem h2CoshG_spec {mid f0 : Binary64 → Binary64}
    (hmid : ∀ a : Binary64, Fin64 a → 0 ≤ val a → val a < 26 →
      Fin64 (mid a) ∧ |val (mid a) - Real.cosh (val a)| ≤ 4 * ulp (Real.cosh (val a)))
    (h0 : CoshSpec64 f0 0) : CoshSpec64 (h2CoshG mid f0) 2 := by
  have hoff : ∀ x : Binary64, ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000 →
      h2CoshG mid f0 x = f0 x := by
    intro x h
    unfold h2CoshG
    simp only [word64_abs_toNat, h2_w26, h, ite_false]
  have hnf : ∀ x : Binary64, ¬ Fin64 x → h2CoshG mid f0 x = f0 x := fun x hx =>
    hoff x (by have := h2_nonfin_word hx; omega)
  have inf_nf : ¬ Fin64 inf64 := by decide
  have ninf_nf : ¬ Fin64 ninf64 := by decide
  obtain ⟨h0f, h0o, h0n, h0i, h0ni⟩ := h0
  refine ⟨fun x hx hc => ?_, fun x hx hc => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000
    · have hxa := (word_cmp hx (c := 0x403a000000000000) (by norm_num)).1 h
      rw [h2_wordAbs26] at hxa
      have e : h2CoshG mid f0 x = mid (ExecFloat.Binary.abs x) := by
        unfold h2CoshG
        simp only [word64_abs_toNat, h2_w26, h, ite_true, ← abs_eq_word]
      rw [e]
      have fa := abs_fin hx
      have va := val_abs hx
      obtain ⟨f1, h1⟩ := hmid _ fa (by rw [va]; exact abs_nonneg _) (by rw [va]; exact hxa)
      rw [va, Real.cosh_abs] at h1
      exact ⟨f1, by norm_num; exact h1⟩
    · rw [hoff x h]
      obtain ⟨f1, h1⟩ := h0f x hx hc
      refine ⟨f1, h1.trans ?_⟩
      have := ulp_ge (Real.cosh (val x))
      have : 0 ≤ ulp (Real.cosh (val x)) := le_trans (by positivity) this
      norm_num; linarith only [this]
  · by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000
    · exfalso
      have hxa := (word_cmp hx (c := 0x403a000000000000) (by norm_num)).1 h
      rw [h2_wordAbs26] at hxa
      have : Real.cosh (val x) ≤ Real.cosh 26 := by
        rw [← Real.cosh_abs (val x)]; exact Real.cosh_le_cosh.2 (by
          rw [abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 26)]; exact hxa.le)
      have h26 : Real.cosh 26 < 2 ^ 1024 := by
        rw [Real.cosh_eq]
        have e1 : Real.exp 26 < 2 ^ 1024 := by
          have := Real.exp_one_lt_d9
          calc Real.exp 26 = Real.exp 1 ^ 26 := by rw [← Real.exp_nat_mul]; norm_num
            _ < 3 ^ 26 := pow_lt_pow_left₀ (by linarith only [this]) (Real.exp_pos 1).le
              (by norm_num)
            _ < 2 ^ 1024 := by norm_num
        have e2 : Real.exp (-26) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
        linarith only [e1, e2]
      linarith only [this, h26, hc]
    · rw [hoff x h]; exact h0o x hx hc
  · rw [hnf x (fun hf => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf))]
    exact h0n x hx
  · rw [hnf _ inf_nf]; exact h0i
  · rw [hnf _ ninf_nf]; exact h0ni

/-- **`cosh_p2`** is within 4 ulp, with `f0` faithful. -/
theorem h2CoshFn_spec {W : H2Words} {inv : ℚ} {M : ℕ} {l2l c3 c4 c5 : ℚ}
    (hI : H2KerInst W inv M l2l c3 c4 c5) {f0 : Mathri.IR.Fn1D} (h0 : CoshSpec64 f0.run 0)
    (name : String) : CoshSpec64 (h2CoshFn W f0 name).run 2 := by
  have e : (h2CoshFn W f0 name).run = h2CoshG (h2ChF W) f0.run := funext (h2CoshFn_run W f0 name)
  rw [e]
  refine h2CoshG_spec (fun a fa a0 a1 => ?_) h0
  obtain ⟨f1, h1⟩ := h2Ch_spec hI fa a0 a1
  refine ⟨f1, h1.trans ?_⟩
  have := ulp_ge (Real.cosh (val a))
  have : 0 ≤ ulp (Real.cosh (val a)) := le_trans (by positivity) this
  linarith only [this]

end Mathri.Sinh
