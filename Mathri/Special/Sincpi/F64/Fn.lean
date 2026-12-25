/-
`sincpi` in binary64 without FMA (`pdFn`), within an ulp. With `a = |x|`:

    |x| < 2^-27     1
    |x| ≥ 2^52      +0: an integer
    otherwise       a = 2m + (K + t)/128, exact, |t| ≤ 1/2           (`Mathri.Pi.ppRed`)
                    a an integer (t = 0 and 128 | K): +0
                    (rh, rl) ≈ t·π/128                               (`Mathri.Pi.ppnDD`)
                    (h, l) ≈ sin(Kπ/128 + rh + rl) = sin(πa)         (`Mathri.NoFma.nfCRKP`)
                    ((h, l)·(1/π))/a, rounded once                   (`ipPair`, `Mathri.Special.Sinc.dqPair`)
    ±∞              +0;  NaN: NaN
-/
module

public import Mathri.Special.Sincpi.F64.InvPi
public import Mathri.Special.Sinc.F64.Quot
public import Mathri.Special.Sincpi.Spec
public import Mathri.Special.F64.WideShell
public import Mathri.Pi.F64.NoFma
public import Mathri.Special.Sin.F64.NoFma.AbsPair
import Mathri.Special.Sinc.Real
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.EFT

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Sincpi.F64

open Mathri.IR Mathri.F64 Mathri.NoFma Mathri.Pi Mathri.Tan Mathri.Sin Mathri.Special.Sinc
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- Whether `t = ±0` and `i ≡ 0 (mod 128)`: `a` is an integer. -/
def pdInt (t : Binary64) (i : BitVec 32) : Prop :=
  (((bits64 t &&& 0x7fffffffffffffff#64) ||| (i &&& 127#32).setWidth 64).toNat < (1#64).toNat)

instance (t : Binary64) (i : BitVec 32) : Decidable (pdInt t i) :=
  inferInstanceAs (Decidable (_ < _))

/-- The result on `a = |x|`, `2^-27 ≤ a < 2^52`. -/
def pdMain (a : Binary64) : Binary64 :=
  let t := (ppRed a).1
  let i := ppIdx (ppRed a).2
  if pdInt t i then zero64
  else
    let r := nfCRKP Mathri.Sin.F64.TableData.T.ws i (ppnDD t).1 (ppnDD t).2
    let q := ipPair r.1 r.2
    dqPair q.1 q.2 a

/-- The context of the pair kernel. -/
abbrev PdCtx (Γ : List Ty) : List Ty :=
  .f64 :: .f64 :: .u32 :: .f64 :: .f64 :: .u32 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ

/-- The pair kernel, the product by `1/π` and the quotient, in the context
`[rl, rh, i, l, p, i, t, kf, y, a2, n2, h, a, …]`. -/
def pdRestIR (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) (.tup [.f64, .f64]))
    {Γ : List Ty} : Exp (PdCtx Γ) .f64 :=
  -- [L, H, rl, rh, i, l, p, i, t, kf, y, a2, n2, h, a]
  .unpack kerIR <|
  -- [T, P, L, H, rl, rh, i, l, p, i, t, kf, y, a2, n2, h, a]
  .unpack (names := ["P", "T"]) ipPairIR <|
  -- [T, P, a]
  .let_ "T" (v# 16) <| .let_ "" (v# 2) <| .let_ "" (v# 2) dqPairIR

/-- `unpack` of a pair whose value is known. -/
theorem unpack2_eval {Γ : List Ty} {t : Ty} {e : Exp Γ (.tup [.f64, .f64])}
    {body : Exp (.f64 :: .f64 :: Γ) t} {names : List String} {ρ : Env Γ} {x y : Binary64}
    (h : e.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = (x, y, ())) :
    (Exp.unpack e body names).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x ρ)) := by
  change body.evalP _ (Env.pushT (e.evalP _ ρ) ρ) = _
  rw [h]
  rfl

theorem let_eval {Γ : List Ty} {s t : Ty} {e : Exp Γ s} {body : Exp (s :: Γ) t} {ρ : Env Γ}
    {x : s.denote} (h : e.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = x) :
    (Exp.let_ "" e body).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) := by
  subst h; rfl

/-- The last three bindings. -/
theorem pdTail_eval {Δ : List Ty} {body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Δ) .f64}
    {v : Var Δ .f64} {n : String} {a T P : Binary64} {ρ : Env Δ} (ha : ρ.get v = a) :
    (Exp.let_ n (.var (.succ (.succ v))) (.let_ "" (v# 2) (.let_ "" (v# 2) body))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons T (.cons P ρ)) =
      body.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons T (.cons P (.cons a (.cons T (.cons P ρ))))) := by
  subst ha; rfl

theorem pdRestIR_eval {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) (.tup [.f64, .f64])}
    {kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64} (hk : PairIR kerIR kp)
    {Γ : List Ty} (rl rh l p t kf y a2 n2 h a : Binary64) (i i' : BitVec 32)
    (ρ : Env Γ) : (pdRestIR kerIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons rl (.cons rh (.cons i (.cons l (.cons p (.cons i' (.cons t (.cons kf (.cons y
        (.cons a2 (.cons n2 (.cons h (.cons a ρ))))))))))))) =
      dqPair (ipPair (kp i rh rl).1 (kp i rh rl).2).1 (ipPair (kp i rh rl).1 (kp i rh rl).2).2 a := by
  unfold pdRestIR
  refine (unpack2_eval (hk i rh rl _)).trans ?_
  refine (unpack2_eval (ipPairIR_eval _ _ _)).trans ?_
  refine (pdTail_eval (a := a) rfl).trans ?_
  exact dqPairIR_eval _ _ a _

/-- `pdMain` in the context `[a, …]`. -/
def pdMainIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [h, a]
  .let_ "h" (.mul64 (v# 0) (.f64 wHalf)) <|
  -- [n2, h, a]
  .let_ "n2" (.sub64 (.add64 (v# 0) (.f64 wCd)) (.f64 wCd)) <|
  -- [a2, n2, h, a]
  .let_ "a2" (.sub64 (v# 2) (.add64 (v# 0) (v# 0))) <|
  -- [y, a2, n2, h, a]
  .let_ "y" (.mul64 (v# 0) (.f64 w128d)) <|
  -- [kf, y, a2, n2, h, a]
  .let_ "kf" (.add64 (v# 0) (.f64 wCd)) <|
  -- [t, kf, y, a2, n2, h, a]
  .let_ "t" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wCd))) <|
  -- [i, t, kf, y, a2, n2, h, a]
  .let_ "i" (.trunc (.bits64 (v# 1))) <|
  .ite (.ult (.or (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
      (.zext (.and (v# 0) (.word 127#32)))) (.word 1#64))
    (.f64 0) <|
  -- [p, i, t, …]
  .let_ "p" (.mul64 (hiIR (.f64 wP1) 27) (hiIR (v# 1) 26)) <|
  -- [l, p, i, t, …]
  .let_ "l" (.add64 (.add64 (.mul64 (hiIR (.f64 wP1) 27) (.sub64 (v# 2) (hiIR (v# 2) 26)))
      (.mul64 (.sub64 (.f64 wP1) (hiIR (.f64 wP1) 27)) (v# 2))) (.mul64 (v# 2) (.f64 Mathri.Pi.wP2))) <|
  -- [i, l, p, i, t, …]
  .let_ "i" (v# 2) <|
  -- [rh, i, l, p, i, t, …]
  .let_ "rh" (.add64 (v# 2) (v# 1)) <|
  -- [rl, rh, i, l, p, i, t, kf, y, a2, n2, h, a]
  .let_ "rl" (.add64 (.sub64 (v# 3) (v# 0)) (v# 2)) <|
  pdRestIR sinPairKer

set_option maxRecDepth 10000 in
theorem pdMainIR_eval {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (pdMainIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = pdMain a := by
  simp only [pdMainIR, hiIR, Exp.evalP, Env.get, decide_eq_true_eq]
  unfold pdMain
  refine if_congr Iff.rfl rfl ?_
  exact pdRestIR_eval sinPairKer_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- `|x| ≥ 2^-27`, in the context `[|x|'s word, x]`. -/
def pdK : Exp [.u64, .f64] .f64 :=
  .ite (.ult (v# 0) (.word (0x4330000000000000#64)))
    (.let_ "" (.ofBits64 (v# 0)) pdMainIR) (.f64 0)

/-- The model of `pdK`. -/
def pdKF (w : BitVec 64) : Binary64 :=
  if w.toNat < (0x4330000000000000#64).toNat then pdMain (d64 w.toNat) else zero64

/-- The program. -/
def pdFn (name : String) : Fn1D :=
  ⟨name, shellIR (0x3e40000000000000#64) (0#64) (.f64 0x3ff0000000000000) pdK⟩

theorem pdFn_run (name : String) : (pdFn name).run =
    shellF (0x3e40000000000000#64) (0#64) (fun _ _ => one64) (fun w _ => pdKF w) := by
  refine shellIR_run _ _ _ _ _ _ _ (fun w x => rfl) (fun w x => ?_)
  unfold pdK pdKF
  simp only [Exp.eval, Exp.evalP, Env.get, decide_eq_true_eq]
  exact if_congr Iff.rfl (pdMainIR_eval _ _) rfl

/-! ## The specification -/

theorem sincpi_abs (v : ℝ) : sincpiR |v| = sincpiR v := by
  rcases abs_choice v with h | h <;> rw [h]
  unfold sincpiR
  rw [mul_neg, Real.sinc_neg]

theorem sincpi_int {n : ℤ} (hn : n ≠ 0) : sincpiR n = 0 := by
  unfold sincpiR
  have h0 : Real.pi * (n : ℝ) ≠ 0 := mul_ne_zero Real.pi_ne_zero (by exact_mod_cast hn)
  rw [Real.sinc_of_ne_zero h0, mul_comm Real.pi, Real.sin_int_mul_pi, zero_div]

/-- `1` below `2^-27`. -/
theorem small_spec {v : ℝ} (h : |v| < 1 / 2 ^ 27) :
    Fin64 one64 ∧ |val one64 - sincpiR v| ≤ ulp (sincpiR v) := by
  obtain ⟨f, e⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  push_cast at e
  refine ⟨f, ?_⟩
  rw [one64, e]
  have h0 : |Real.pi * v| ≤ 63 / 20 * (1 / 2 ^ 27) := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := Real.pi_lt_d2
    norm_num at this
    gcongr
  have h1 := sinc_small (h0.trans (by norm_num))
  have h2 := mul_self_le_mul_self (abs_nonneg _) h0
  rw [← sq_abs] at h1
  have h3 := ulp_ge (Real.sinc (Real.pi * v))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at h3
  have h4 := (abs_le.1 h1).2
  have h5 := le_abs_self (Real.sinc (Real.pi * v))
  unfold sincpiR
  norm_num at h1 h2 h3 h4 ⊢
  linarith only [h1, h2, h3, h4, h5]

theorem pdInt_iff (t : Binary64) (i : BitVec 32) :
    pdInt t i ↔ ExecFloat.Binary.toNatBits t % 2 ^ 63 = 0 ∧ i.toNat % 128 = 0 := by
  unfold pdInt
  rw [BitVec.toNat_or, word64_abs_toNat, BitVec.toNat_setWidth, BitVec.toNat_and,
    show (127#32).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (1#64).toNat = 1 from rfl]
  have h1 : i.toNat % 2 ^ 7 % 2 ^ 64 = i.toNat % 128 := by omega
  rw [h1, Nat.lt_one_iff, Nat.or_eq_zero_iff]

set_option maxRecDepth 10000 in
/-- **The main path** for a finite `2^-27 ≤ a < 2^52`. -/
theorem pdMain_spec {a : Binary64} (ha : Fin64 a) (hlo : 1 / 2 ^ 27 ≤ val a) (hhi : val a < 2 ^ 52) :
    Fin64 (pdMain a) ∧ |val (pdMain a) - sincpiR (val a)| ≤ ulp (sincpiR (val a)) ∧
      ∀ n : ℤ, val a = n → val (pdMain a) = 0 := by
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) hlo
  have hlo60 : (2 : ℝ) ^ (-60 : ℤ) ≤ val a := le_trans (by norm_num) hlo
  obtain ⟨K, m, hidx, hft, htv, hT, -, hz⟩ := ppRed_spec ha hlo60 hhi
  unfold pdMain
  dsimp only
  set t := (ppRed a).1
  set i := ppIdx (ppRed a).2
  have key : pdInt t i ↔ ∃ n : ℤ, val a = n := by
    rw [pdInt_iff]
    constructor
    · rintro ⟨h0, h128⟩
      have hv := (zero_of_magword (x := t) h0).2
      rw [hv] at htv
      obtain ⟨j, hj⟩ : ∃ j, K = 128 * j := ⟨K / 128, by omega⟩
      refine ⟨j + 2 * m, ?_⟩
      rw [hj] at htv; push_cast at htv ⊢; linarith only [htv]
    · rintro ⟨n, hn⟩
      rw [hn] at hT htv
      have hT' : |((128 * (n - 2 * m) - K : ℤ) : ℝ)| < 1 := by push_cast; linarith only [hT]
      have hT0 : 128 * (n - 2 * m) - K = 0 := by
        have : |128 * (n - 2 * m) - K| < 1 := by exact_mod_cast hT'
        exact Int.abs_lt_one_iff.1 this
      have hv : val t = 0 := by
        rw [htv]; exact_mod_cast hT0
      exact ⟨word_zero hft hv, by omega⟩
  by_cases hi : pdInt t i
  · obtain ⟨n, hn⟩ := key.1 hi
    rw [ite_eq_left hi]
    have hn0 : n ≠ 0 := by
      rintro rfl; rw [hn] at a0; norm_num at a0
    refine ⟨zero64_spec.1, ?_, fun _ _ => zero64_spec.2⟩
    rw [zero64_spec.2, hn, sincpi_int hn0, sub_self, abs_zero]
    exact le_trans (by positivity) (ulp64_ge_min 0)
  · have hn : ∀ n : ℤ, val a ≠ n := fun n h => hi (key.2 ⟨n, h⟩)
    rw [ite_eq_right hi]
    have hS := sin_pi_lower64 (onGrid_val ha) hlo60 hn
    have hS1 := Real.abs_sin_le_one (Real.pi * val a)
    have htb : |val t| ≤ 1 / 2 := by rw [htv]; exact hT
    obtain ⟨frh, frl, hh, hl, hrh0, hred⟩ := ppnDD_ok hft htb hz
    have hX : Real.pi * val a = K * Real.pi / 128 + val t * Real.pi / 128 + m * (2 * Real.pi) := by
      rw [htv]; ring
    have hk : NfKerPOK (nfCRKP Mathri.Sin.F64.TableData.T.ws) :=
      nfCRKP_ok Mathri.Sin.F64.TableData.T_ok d1TabCR_ok
    obtain ⟨f1, f2, h1, h2⟩ := hk (X := Real.pi * val a) (r := val t * Real.pi / 128) hidx frh frl hh
      hl hrh0 (by rw [hX, Real.sin_add_int_mul_two_pi]) (pp_r_le htb)
      (hred.trans (by
        have := abs_nonneg (val t * Real.pi / 128)
        have e : (1 : ℝ) / 2 ^ 180 ≤ 1 / 2 ^ 126 := by norm_num
        linarith only [this, e])) hS
    obtain ⟨g1, g2, h3, h4⟩ := ipPair_spec f1 f2 hS hS1 h1 h2
    have hpi := Real.pi_pos
    have hq : sincpiR (val a) = Real.sin (Real.pi * val a) / Real.pi / val a := by
      unfold sincpiR
      rw [Real.sinc_of_ne_zero (mul_pos hpi a0).ne', div_div]
    have aS : |Real.sin (Real.pi * val a) / Real.pi| = |Real.sin (Real.pi * val a)| / Real.pi := by
      rw [abs_div, abs_of_pos hpi]
    obtain ⟨f, z, ez, hz'⟩ := dqPair_spec g1 g2 ha (by
        rw [aS, le_div_iff₀ hpi]
        have := Real.pi_lt_four
        have k : (1 : ℝ) / 2 ^ 64 * Real.pi ≤ 1 / 2 ^ 64 * 4 := by gcongr
        norm_num at k hS ⊢
        linarith only [k, hS]) (by
        rw [aS, div_le_iff₀ hpi]
        have := Real.pi_gt_three
        norm_num
        linarith only [this, hS1]) h3 h4 (le_trans (by norm_num) hlo)
      (hhi.le.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    refine ⟨f, ?_, fun n h => absurd h (hn n)⟩
    rw [ez, hq]
    refine faithful (hz'.trans ?_)
    have h5 := ulp_ge (Real.sin (Real.pi * val a) / Real.pi / val a)
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at h5
    have h6 := abs_nonneg (Real.sin (Real.pi * val a) / Real.pi / val a)
    linarith only [h5, h6]

/-- **The kernel** for `|x| ≥ 2^-27`. -/
theorem pdKF_spec {x : Binary64} (hx : Fin64 x) (h : 1 / 2 ^ 27 ≤ |val x|) :
    Fin64 (pdKF (bits64 x &&& 0x7fffffffffffffff#64)) ∧
      |val (pdKF (bits64 x &&& 0x7fffffffffffffff#64)) - sincpiR (val x)| ≤ ulp (sincpiR (val x)) ∧
      ∀ n : ℤ, val x = n → val (pdKF (bits64 x &&& 0x7fffffffffffffff#64)) = 0 := by
  have hn := word_normal (le_trans (by norm_num) h)
  obtain ⟨fa, -, e1, e3⟩ := sp64_abs hx hn
  rw [← e3] at e1
  have eC : (0x4330000000000000#64).toNat = 0x4330000000000000 := rfl
  have eW : wordAbs 0x4330000000000000 = 2 ^ 52 := by unfold wordAbs; norm_num
  unfold pdKF
  by_cases hc : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x4330000000000000#64).toNat
  · rw [ite_eq_left hc]
    rw [word64_abs_toNat, eC] at hc
    have hlt := (word_cmp hx (c := 0x4330000000000000) (by norm_num)).1 hc
    rw [eW] at hlt
    obtain ⟨f, l1, l2⟩ := pdMain_spec fa (by rw [e1]; exact h) (by rw [e1]; exact hlt)
    rw [e1, sincpi_abs] at l1
    refine ⟨f, l1, fun n hv => ?_⟩
    rcases abs_choice (val x) with h' | h'
    · exact l2 n (by rw [e1, h', hv])
    · exact l2 (-n) (by rw [e1, h', hv]; push_cast; ring)
  · rw [ite_eq_right hc]
    rw [word64_abs_toNat, eC] at hc
    have hge := word_ge hx (c := 0x4330000000000000) (by norm_num) hc
    rw [eW] at hge
    obtain ⟨n, hv⟩ := exists_int_of_le (onGrid_val hx) 52 (by norm_num at hge ⊢; exact hge)
    rw [show (52 - 52 : ℤ) = 0 by norm_num, zpow_zero, mul_one] at hv
    have hn0 : n ≠ 0 := by
      rintro rfl; rw [hv] at hge; norm_num at hge
    refine ⟨zero64_spec.1, ?_, fun _ _ => zero64_spec.2⟩
    rw [zero64_spec.2, hv, sincpi_int hn0, sub_self, abs_zero]
    exact le_trans (by positivity) (ulp64_ge_min 0)

/-- **`sincpi` within an ulp** on every finite input, without FMA. -/
theorem pdFn_spec (name : String) : SincpiSpec64 (pdFn name).run 0 := by
  have eT : (0x3e40000000000000#64).toNat = 0x3e40000000000000 := rfl
  have eW : wordAbs 0x3e40000000000000 = 1 / 2 ^ 27 := by unfold wordAbs; norm_num
  rw [pdFn_run]
  refine ⟨fun x hx => ?_, fun x hx h0 => ?_, shellF_inf.1, shellF_inf.2, fun x hx n hn hv => ?_,
    fun x hx => shellF_nan hx⟩
  · rw [zpow_zero, one_mul]
    by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e40000000000000
    · rw [shellF_small hx (by rw [eT]; exact h)]
      have h1 := (word_cmp hx (c := 0x3e40000000000000) (by norm_num)).1 h
      rw [eW] at h1
      exact small_spec h1
    · rw [shellF_fin hx (by rw [eT]; exact h)]
      have h1 := word_ge hx (c := 0x3e40000000000000) (by norm_num) h
      rw [eW] at h1
      obtain ⟨f, l, -⟩ := pdKF_spec hx h1
      exact ⟨f, l⟩
  · exact shellF_small hx (by rw [sp64_zero hx h0, eT]; norm_num)
  · have h1 : (1 : ℝ) ≤ |val x| := by rw [hv]; exact_mod_cast Int.one_le_abs hn
    have h : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e40000000000000 := fun hc => by
      have h2 := (word_cmp hx (c := 0x3e40000000000000) (by norm_num)).1 hc
      rw [eW] at h2
      norm_num at h2
      linarith only [h1, h2]
    rw [shellF_fin hx (by rw [eT]; exact h)]
    exact (pdKF_spec hx (le_trans (by norm_num) h1)).2.2 n hv

end Mathri.Special.Sincpi.F64
