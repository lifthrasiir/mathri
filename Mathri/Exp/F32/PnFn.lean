/-
The binary32 `expf_p6` and `expf_p16` as MathriIR programs, and their promise: within `2^N` ulp
for a kernel within `εk` of `e^r` with `εk + 1/4000000 ≤ 2^(N-24)`.

    if (bits(x) & 0x7fffffff) < 0x42ae0000     -- |x| < 87, also excludes NaN and ±∞
      the fast path of `Mathri.Exp.F32.PnRed`: p(r)·2^n, in binary32, the kernel `p` by
      Horner's scheme (`Mathri.Exp2.e2pK`, `Mathri.Exp2.e2pKIR`)
    else
      the faithful `expf_p0` (`Mathri.Exp.F32.Fn`), on the same `x`

The kernel is that of `exp2f` on other coefficients: `p ≈ e^r` on `|r| ≤ 0.3466` (`epKL_rel`).
-/
module

public import Mathri.Exp.F32.PnRed
public import Mathri.Exp.F32.P1.Fn
public import Mathri.Exp2.F32.PnFn
public import Mathri.Exp2.F32.PnPoly
public import Mathri.Exp.F32.P1.Poly

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F32 Mathri.Kernel Mathri.Exp2 FloatLib.Floats Finset
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## The kernel -/

/-- `eT 10` is within `2^-36` of `e^r` on `|r| ≤ 0.3466`. -/
private theorem eT_near' {r : ℝ} (hr : |r| ≤ 1733 / 5000) :
    |Real.exp r - eT 10 r| ≤ 1 / 2 ^ 36 := by
  have hb := Real.exp_bound (x := r) (hr.trans (by norm_num)) (n := 10) (by norm_num)
  refine hb.trans ?_
  have hp : |r| ^ 10 ≤ (1733 / 5000) ^ 10 := pow_le_pow_left₀ (abs_nonneg _) hr 10
  calc |r| ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * (10 : ℕ)))
      ≤ (1733 / 5000) ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * (10 : ℕ))) := by gcongr
    _ ≤ 1 / 2 ^ 36 := by norm_num [Nat.factorial]

/-- **The kernel's relative error** with coefficients up to `2`, from one inequality in `r` that
an instance checks with `interval`. -/
theorem epKL_rel {cs : List Binary32} (hcs : ∀ d ∈ cs, Fin32 d) (hc2 : ∀ d ∈ cs, |val d| ≤ 2)
    {ε : ℝ}
    (hnum : ∀ r ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000),
      hornerE r 0 1 (cs.map val) + (|hornerR r 1 (cs.map val) - eT 10 r| + 1 / 2 ^ 36) ≤
        ε * Real.exp r)
    {r : Binary32} (hr : Fin32 r) (h : |val r| ≤ 1733 / 5000) :
    Fin32 (e2pK cs r) ∧ |val (e2pK cs r) - Real.exp (val r)| ≤ ε * Real.exp (val r) := by
  obtain ⟨hONE, hONEv⟩ := e2ONE_dec
  have hsafe : hornerSafe (val r) 0 (val e2ONE) (cs.map val) := by
    rw [hONEv]
    refine (horner_le2 (h.trans (by norm_num)) 1 _ (by norm_num) ?_).2.2
    intro d hd
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    exact hc2 d' hd'
  obtain ⟨hfin, herr⟩ := horner_spec r (val r) 0 hr (by rw [sub_self, abs_zero]) e2ONE cs hONE
    hcs hsafe
  rw [hONEv] at herr
  refine ⟨hfin, ?_⟩
  have hT := eT_near' h
  have hn := hnum (val r) ⟨by linarith only [(abs_le.1 h).1], (abs_le.1 h).2⟩
  unfold e2pK
  calc |val (hornerF r e2ONE cs) - Real.exp (val r)|
      ≤ |val (hornerF r e2ONE cs) - hornerR (val r) 1 (cs.map val)| +
          (|hornerR (val r) 1 (cs.map val) - eT 10 (val r)| + |Real.exp (val r) - eT 10 (val r)|) := by
        refine (abs_sub_le _ (hornerR (val r) 1 (cs.map val)) _).trans (add_le_add le_rfl ?_)
        rw [abs_sub_comm (Real.exp (val r))]
        exact abs_sub_le _ _ _
    _ ≤ ε * Real.exp (val r) := by linarith only [herr, hT, hn]

/-! ## The Lean model -/

/-- The whole function: the fast path `F` below `87` in magnitude, the faithful function of `E`
otherwise. -/
def epgLF (E : EfWords) (F : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x42ae0000#32).toNat then F x
  else efF E [] x

/-- The whole function: the fast path on the kernel `K` below `87` in magnitude, the faithful
function of `E` otherwise. -/
def epLF (E : EfWords) (K : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  epgLF E (epFastL K) x

/-! ## The program -/

/-- The fast path on `x` (variable 0), with the kernel `ker` on `r` (variable 0). -/
def epFastLIR {Γ : List Ty} (ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) :
    Exp (.f32 :: Γ) .f32 :=
  -- t: context [t, x]
  .note (.rem "Reduction: e^x = 2^n * e^r.") <|
  .note (.rem "Adding 1.5*2^23 leaves the integer n in the low bits of t.") <|
  .let_ "t" (.fma (v# 0) (.f32 0x3fb8aa3b) (.f32 0x4b400000))
  -- r: context [r, t, x]
  (.note (.rem "r = x - n*log(2) by one FMA.") <|
    .let_ "r" (.fma (.sub (v# 0) (.f32 0x4b400000)) (.f32 0xbf317218) (v# 1))
    (.note (.rem "The result is kernel(r) * 2^n, the power added to the exponent field.") <|
      .mul ker (.ofBits (.shl (.iadd (.bits (v# 1)) (.word wK)) 23))))

/-- The whole program on a fast path `fast` (variable 0 is `x`). -/
def epgLIR (E : EfWords) (fast : Exp [.f32] .f32) : Exp [.f32] .f32 :=
  .note (.rem "Fast path for |x| < 87; else (also NaN, inf) the faithful program.") <|
  .ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x42ae0000#32))
    fast (e2IRG wHiE32 wLoE32 (efKerIR E) [] .empty)

/-- The whole program. -/
def epLIR (E : EfWords) (ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) : Exp [.f32] .f32 :=
  epgLIR E (epFastLIR ker)

/-- The function a fast path names. -/
def epgLFn (E : EfWords) (fast : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, epgLIR E fast⟩

/-- The function an instance names. -/
def epLFn (E : EfWords) (ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32) (name : String) : Fn1 :=
  epgLFn E (epFastLIR ker) name

/-- A fast path program that evaluates to the model `F`. -/
theorem epgLFn_run (E : EfWords) {fast : Exp [.f32] .f32} {F : Binary32 → Binary32}
    (hF : ∀ x : Binary32,
      fast.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = F x)
    (name : String) (x : Binary32) :
    (epgLFn E fast name).run x = epgLF E F x := by
  have h0 := e2IRG_eval wHiE32 wLoE32 (efKerIR_eval E) [] .empty x
  unfold Exp.eval at h0
  unfold epgLFn Fn1.run Exp.eval epgLIR
  simp only [Exp.evalP, Env.get, hF, decide_eq_true_eq, h0]
  rfl

private theorem epLFn_run (E : EfWords) {ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32}
    {K : Binary32 → Binary32}
    (hker : ∀ {Δ : List Ty} (r : Binary32) (ρ : Env Δ),
      (ker (Δ := Δ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) = K r)
    (name : String) (x : Binary32) :
    (epLFn E ker name).run x = epLF E K x :=
  epgLFn_run E (fun x => by
    unfold epFastLIR
    simp only [Exp.evalP, Env.get, hker]
    rfl) name x

/-! ## The test on the word -/

/-- Below the word of `87`, `x` is finite and `|x| < 87`. -/
private theorem epL_cond {x : Binary32}
    (h : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x42ae0000#32).toNat) : Fin32 x ∧ |val x| < 87 := by
  obtain ⟨hf, hv⟩ := abs_lt_of_word (M := 11403264) (by norm_num) (by norm_num) (h.trans_eq rfl)
  exact ⟨hf, hv.trans_eq (by norm_num)⟩

/-! ## The promise -/

/-- **Within `2^N` ulp**, from a fast path `F` within `ε ≤ 2^(N-24)` (relatively) of `e^x` on
`|x| < 87`, with no axiom. -/
theorem epgLFn_spec {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : EfInst E c1 c2 c3 c4 c5 n il) {fast : Exp [.f32] .f32} {F : Binary32 → Binary32}
    (hF : ∀ x : Binary32,
      fast.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = F x)
    (name : String) {N : ℤ} (hN : 0 ≤ N) {ε : ℝ} (hε : ε ≤ 2 ^ N * 2 ^ (-24 : ℤ))
    (hK : ∀ x : Binary32, Fin32 x → |val x| < 87 →
      Fin32 (F x) ∧ |val (F x) - Real.exp (val x)| ≤ ε * Real.exp (val x)) :
    ExpSpec32 (epgLFn E fast name).run N := by
  have hrun : (epgLFn E fast name).run = epgLF E F :=
    funext (epgLFn_run E hF name)
  obtain ⟨hp0, hhi, hlo, hnan, hinf, hninf⟩ := efFn_faithful hI name
  have hrun0 : (efFn E [] name).run = efF E [] := funext (efFn_run E [] name _)
  rw [hrun0] at hp0 hhi hlo hnan hinf hninf
  rw [hrun]
  have hL : (69 / 100 : ℝ) ≤ Real.log 2 := by
    obtain ⟨h1, -⟩ := Mathri.Real.ln2_mem
    have : (69 / 100 : ℝ) ≤ (Mathri.Real.ln2Lo : ℝ) := by unfold Mathri.Real.ln2Lo; norm_num
    linarith only [this, h1]
  have hslow : ∀ x : Binary32, ¬ (Fin32 x ∧ |val x| < 87) → epgLF E F x = efF E [] x := by
    intro x hx
    unfold epgLF
    rw [ite_eq_right (fun h => hx (epL_cond h))]
  refine ⟨fun x hx hmax => ?_, fun x hx h => ?_, fun x hx h => ?_, ?_, ?_, ?_⟩
  · by_cases hc : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (0x42ae0000#32).toNat
    · obtain ⟨hf, hb⟩ := hK x hx (epL_cond hc).2
      have he : epgLF E F x = F x := by unfold epgLF; rw [ite_eq_left hc]
      rw [he]
      refine ⟨hf, hb.trans ?_⟩
      have hT := Real.exp_pos (val x)
      have hu := ulp_ge (Real.exp (val x))
      rw [abs_of_pos hT] at hu
      have h1 : ε * Real.exp (val x) ≤ 2 ^ N * 2 ^ (-24 : ℤ) * Real.exp (val x) :=
        mul_le_mul_of_nonneg_right hε hT.le
      have h2 : (2 : ℝ) ^ N * (2 ^ (-24 : ℤ) * Real.exp (val x)) ≤
          2 ^ N * ulp (Real.exp (val x)) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      exact h1.trans (by rw [mul_assoc]; exact h2)
    · have he : epgLF E F x = efF E [] x := by unfold epgLF; rw [ite_eq_right hc]
      rw [he]
      obtain ⟨hf, hb⟩ := hp0 x hx hmax
      refine ⟨hf, hb.trans ?_⟩
      have hu := (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge (Real.exp (val x)))
      have : (2 : ℝ) ^ (0 : ℤ) ≤ 2 ^ N := zpow_le_zpow_right₀ (by norm_num) hN
      exact mul_le_mul_of_nonneg_right this hu
  · rw [hslow x (fun hc => by linarith only [(abs_lt.1 hc.2).2, h, hL])]
    exact hhi x hx h
  · rw [hslow x (fun hc => by linarith only [(abs_lt.1 hc.2).1, h, hL])]
    exact hlo x hx h
  · intro x hx
    rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact hnan x hx
  · rw [hslow inf32 (fun hc => absurd hc.1 (by decide))]; exact hinf
  · rw [hslow ninf32 (fun hc => absurd hc.1 (by decide))]; exact hninf

/-- **Within `2^N` ulp**, from the kernel's relative error `εk ≤ 2^-8` on `|r| ≤ 0.3466`, with
`εk + 1/4000000 ≤ 2^(N-24)`, with no axiom. -/
theorem epLFn_spec {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : EfInst E c1 c2 c3 c4 c5 n il) {ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32}
    {K : Binary32 → Binary32}
    (hker : ∀ {Δ : List Ty} (r : Binary32) (ρ : Env Δ),
      (ker (Δ := Δ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) = K r)
    (name : String) {N : ℤ} (hN : 0 ≤ N) {εk : ℝ} (hε0 : 0 ≤ εk) (hε8 : εk ≤ 1 / 2 ^ 8)
    (hε : εk + 1 / 4000000 ≤ 2 ^ N * 2 ^ (-24 : ℤ))
    (hK : ∀ r : Binary32, Fin32 r → |val r| ≤ 1733 / 5000 →
      Fin32 (K r) ∧ |val (K r) - Real.exp (val r)| ≤ εk * Real.exp (val r)) :
    ExpSpec32 (epLFn E ker name).run N :=
  epgLFn_spec hI (F := epFastL K) (fun x => by
    unfold epFastLIR
    simp only [Exp.evalP, Env.get, hker]
    rfl) name hN hε (fun _ hx h => epFastL_spec hε0 hε8 hK hx h)

end Mathri.Exp
