/-
The endings of `powf` and `powrf`'s programs of the caller's rounding mode against `2^X`:
`pnC_spec`, the faithful one is within `2^p` ulp; `crC_eq`, the correctly rounded one is NaN or what
`crM` gives.
-/
module

public import Mathri.Pow.F32.AnyMode.Clamp
import Mathri.Pow.F32.CR.Fma.FastRed
import Mathri.Pow.F32.Shell
import Mathri.F32.RndW
import Mathri.F32.Class
import Mathri.F32.Bits
import Mathri.F32.Interval
import Mathri.F32.EFT
import Mathri.F32.RoundUlp
import Mathri.F32.Decode
import Mathri.F64.EFT
import Mathri.F64.Abs
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.ModeRound
import Mathri.F64.Interval
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F32.Any

open Mathri.IR Mathri.Pow Mathri.F64 Mathri.Exp2 Mathri.Pow.F32.Fast FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

private theorem cst {w : ℕ} {q : ℚ} (h : decodes w q = true) :
    Fin64 (f64w w) ∧ val (f64w w) = (q : ℝ) := of_decodes h

/-! ## The faithful ending -/

private theorem clampS_spec {t : Binary64} (ft : Fin64 t) :
    Fin64 (clampS t) ∧ -152 ≤ val (clampS t) ∧ val (clampS t) ≤ 128 ∧
      (128 ≤ val t → val (clampS t) = 128) ∧ (val t ≤ -152 → val (clampS t) = -152) ∧
      (-152 ≤ val t → val t ≤ 128 → val (clampS t) = val t) := by
  have P : Fin64 (f64w wP128) ∧ val (f64w wP128) = 128 := by
    have := cst (w := wP128) (q := 128) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have M : Fin64 (f64w wM152) ∧ val (f64w wM152) = -152 := by
    have := cst (w := wM152) (q := -152) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  set th : Binary64 := if t < f64w wP128 then t else f64w wP128 with hth
  have h : Fin64 th ∧ val th = min (val t) 128 := by
    by_cases c : t < f64w wP128
    · have c' := (lt_iff ft P.1).1 c
      rw [P.2] at c'
      rw [hth, ite_eq_left c]; exact ⟨ft, (min_eq_left c'.le).symm⟩
    · have c' := mt (lt_iff ft P.1).2 c
      rw [P.2, not_lt] at c'
      rw [hth, ite_eq_right c]; exact ⟨P.1, by rw [P.2, min_eq_right c']⟩
  have e : clampS t = if th < f64w wM152 then f64w wM152 else th := rfl
  have r : Fin64 (clampS t) ∧ val (clampS t) = max (min (val t) 128) (-152) := by
    rw [e]
    by_cases c : th < f64w wM152
    · have c' := (lt_iff h.1 M.1).1 c
      rw [h.2, M.2] at c'
      rw [ite_eq_left c]; exact ⟨M.1, by rw [M.2, max_eq_right c'.le]⟩
    · have c' := mt (lt_iff h.1 M.1).2 c
      rw [h.2, M.2, not_lt] at c'
      rw [ite_eq_right c]; exact ⟨h.1, by rw [h.2, max_eq_left c']⟩
  refine ⟨r.1, ?_, ?_, fun c => ?_, fun c => ?_, fun c d => ?_⟩
  · rw [r.2]; exact le_max_right _ _
  · rw [r.2]; exact max_le (min_le_right _ _) (by norm_num)
  · rw [r.2, min_eq_right c, max_eq_left (by norm_num)]
  · rw [r.2, min_eq_left (c.trans (by norm_num)), max_eq_right c]
  · rw [r.2, min_eq_left d, max_eq_left c]

private theorem wordN_toNat {A K : ℕ} (hA : A < 2 ^ 63) (hK : K ≤ A + 0xfffffff) (hK2 : K < 2 ^ 64) :
    (wordN (BitVec.ofNat 64 A) (BitVec.ofNat 64 K)).toNat =
      (A + 0xfffffff + A / 2 ^ 29 % 2 - K) / 2 ^ 29 % 2 ^ 32 := by
  have h1 : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; omega
  have h2 : ((BitVec.ofNat 64 A >>> 29) &&& 1#64).toNat = A / 2 ^ 29 % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, h1, Nat.shiftRight_eq_div_pow,
      show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod]
  have hb : A / 2 ^ 29 % 2 ≤ 1 := by omega
  unfold wordN
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_add,
    BitVec.toNat_add, h1, h2, Nat.shiftRight_eq_div_pow,
    show (0xfffffff#64).toNat = 0xfffffff from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hK2]
  congr 2
  omega

/-- On a positive normal binary64 up to the largest finite binary32, `wordN` is the word of
`rndWF`. -/
private theorem rndWF_wordN {v : Binary64} (h1 : 897 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits v)
    (h2 : ExecFloat.Binary.toNatBits v < 2 ^ 63) :
    F32.rndWF v = ExecFloat.Binary.ofNatBits (wordN (BitVec.ofNat 64
      (ExecFloat.Binary.toNatBits v)) (BitVec.ofNat 64 (896 * 2 ^ 52))).toNat := by
  set A := ExecFloat.Binary.toNatBits v with hAd
  have h1n : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; omega
  have e : F32.rndWB (BitVec.ofNat 64 A) = wordN (BitVec.ofNat 64 A)
      (BitVec.ofNat 64 (896 * 2 ^ 52)) := by
    have a : BitVec.ofNat 64 A &&& 0x7fffffffffffffff#64 = BitVec.ofNat 64 A := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, h1n, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h2]
    have b : BitVec.ofNat 64 A >>> 63 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, h1n, Nat.shiftRight_eq_div_pow]
      show A / 2 ^ 63 = 0
      omega
    have c : ¬ decide ((BitVec.ofNat 64 A >>> 52).toNat < (897#64).toNat) = true := by
      rw [BitVec.toNat_ushiftRight, h1n, Nat.shiftRight_eq_div_pow,
        show (897#64).toNat = 897 from rfl, decide_eq_true_eq]
      omega
    unfold F32.rndWB wordN
    simp only [a, b]
    rw [ite_eq_right c, show (0#64 <<< 31 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
    rfl
  unfold F32.rndWF
  rw [← hAd, e]

private theorem bits_of_pos {v : Binary64} (fv : Fin64 v) (h : 0 < val v) :
    ExecFloat.Binary.toNatBits v < 2 ^ 63 ∧ val v = F64.wordVal (ExecFloat.Binary.toNatBits v) := by
  have a : ExecFloat.Binary.toNatBits v < 2 ^ 63 := by
    by_contra c
    exact absurd ((val_word_sign v fv).2.1 (not_lt.1 c)) (not_le.2 h)
  exact ⟨a, val_eq_wordVal fv a⟩

/-- A bound on the value bounds the word. -/
private theorem word_ge {v : Binary64} {w : ℕ} {q : ℚ} (h : decodes w q = true)
    (hw : w < 2 ^ 63) (e : val v = F64.wordVal (ExecFloat.Binary.toNatBits v)) (c : (q : ℝ) ≤ val v) :
    w ≤ ExecFloat.Binary.toNatBits v := by
  obtain ⟨f, vq⟩ := cst h
  have b : ExecFloat.Binary.toNatBits (f64w w) = w := toNatBits_ofNatBits64 w (by omega)
  have := val_eq_wordVal f (b.trans_lt hw)
  rw [b, vq] at this
  by_contra g
  have := F64.wordVal_lt (not_le.1 g)
  linarith only [this, c, e, ‹(q : ℝ) = F64.wordVal w›]

private theorem word_le {v : Binary64} {w : ℕ} {q : ℚ} (h : decodes w q = true)
    (hw : w < 2 ^ 63) (e : val v = F64.wordVal (ExecFloat.Binary.toNatBits v)) (c : val v ≤ (q : ℝ)) :
    ExecFloat.Binary.toNatBits v ≤ w := by
  obtain ⟨f, vq⟩ := cst h
  have b : ExecFloat.Binary.toNatBits (f64w w) = w := toNatBits_ofNatBits64 w (by omega)
  have := val_eq_wordVal f (b.trans_lt hw)
  rw [b, vq] at this
  by_contra g
  have := F64.wordVal_lt (not_le.1 g)
  linarith only [this, c, e, ‹(q : ℝ) = F64.wordVal w›]

/-- The value of a binary32 word up to `2^24`: it is `N·2^-149`. -/
private theorem low_word {N : ℕ} (h1 : N ≤ 2 ^ 24) :
    F32.Fin32 (ExecFloat.Binary.ofNatBits N : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits N : Binary32) = N * (2 : ℝ) ^ (-149 : ℤ) := by
  have b : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits N : Binary32) = N :=
    F32.toNatBits_ofNatBits32 N (by omega)
  have f : F32.Fin32 (ExecFloat.Binary.ofNatBits N : Binary32) :=
    F32.fin_of_magword (by rw [b]; omega)
  refine ⟨f, ?_⟩
  rw [F32.val_eq_wordVal f (by rw [b]; omega), b]
  unfold F32.wordVal
  by_cases h : N < 2 ^ 23
  · rw [ite_eq_left h]
  rw [ite_eq_right h]
  unfold F32.wordAbs32
  rcases Nat.lt_or_ge N (2 ^ 24) with g | g
  · rw [show N / 2 ^ 23 = 1 by omega, show 2 ^ 23 + N % 2 ^ 23 = N by omega]
    norm_num
  · rw [show N = 2 ^ 24 by omega]
    norm_num

private theorem ulp_low (v : ℝ) : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.ulp v := by
  obtain ⟨c, hc, hu, -, -⟩ := F32.ulp_spec v
  rw [hu]; exact zpow_le_zpow_right₀ (by norm_num) hc

private theorem close_of {z : Binary32} {r : ℝ} {p : ℤ} (hp : 0 ≤ p) (f : F32.Fin32 z)
    (h : |F32.val z - r| ≤ F32.ulp r) : Close32 z r p :=
  .inl ⟨f, h.trans (le_mul_of_one_le_left (le_trans (two_zpow_pos _).le (ulp_low r))
    (one_le_zpow₀ (by norm_num) hp))⟩

/-- `+∞` is within an ulp of a real next to the threshold or past it. -/
theorem inf_close {r : ℝ} {p : ℤ} (hp : 0 ≤ p)
    (h : 2 ^ 128 - 2 ^ 104 - 2 ^ 103 ≤ r) : Close32 (w32 0x7f800000) r p := by
  have r0 : (0 : ℝ) < r := lt_of_lt_of_le (by norm_num) h
  have u : (2 : ℝ) ^ 104 ≤ F32.ulp r := by
    have := F32.ulp_ge_pow (v := r) (E := 127) (by
      rw [abs_of_pos r0, show (2 : ℝ) ^ (127 : ℤ) = 2 ^ 127 by norm_num]
      exact le_trans (by norm_num) h)
    rwa [show (2 : ℝ) ^ ((127 : ℤ) - 23) = 2 ^ 104 by norm_num] at this
  have u2 : F32.ulp r ≤ 2 ^ p * F32.ulp r :=
    le_mul_of_one_le_left (le_trans (by positivity) u) (one_le_zpow₀ (by norm_num) hp)
  refine .inr ⟨?_, ?_⟩
  · unfold infOf32 w32
    rw [ite_eq_right (not_lt.2 r0.le)]
  · rw [abs_of_pos r0, max32_def]
    linarith only [h, u, u2, show (0 : ℝ) < 2 ^ 103 by positivity, show (2 : ℝ) ^ 103 < 2 ^ 104 by norm_num]

/-- The largest finite binary32 is within an ulp of a real next to it. -/
theorem max_close {r : ℝ} {p : ℤ} (hp : 0 ≤ p)
    (h1 : 2 ^ 128 - 2 ^ 104 - 2 ^ 103 ≤ r) (h2 : r ≤ 2 ^ 128 + 2 ^ 103) :
    Close32 (w32 0x7f7fffff) r p := by
  have r0 : (0 : ℝ) < r := lt_of_lt_of_le (by norm_num) h1
  have o := of_toRat32' (v := w32 0x7f7fffff) (q := 2 ^ 128 - 2 ^ 104) (by decide +kernel)
  have ov : F32.val (w32 0x7f7fffff) = 2 ^ 128 - 2 ^ 104 := by rw [o.2]; push_cast; ring
  refine close_of hp o.1 ?_
  rw [ov]
  have u : (2 : ℝ) ^ 104 ≤ F32.ulp r := by
    have := F32.ulp_ge_pow (v := r) (E := 127) (by
      rw [abs_of_pos r0, show (2 : ℝ) ^ (127 : ℤ) = 2 ^ 127 by norm_num]
      exact le_trans (by norm_num) h1)
    rwa [show (2 : ℝ) ^ ((127 : ℤ) - 23) = 2 ^ 104 by norm_num] at this
  rcases le_or_gt r (2 ^ 128) with c | c
  · refine le_trans (abs_le.2 ⟨?_, ?_⟩) u
    · linarith only [c]
    · linarith only [h1, show (2 : ℝ) ^ 103 < 2 ^ 104 by norm_num]
  have u' : (2 : ℝ) ^ 105 ≤ F32.ulp r := by
    have := F32.ulp_ge_pow (v := r) (E := 128) (by
      rw [abs_of_pos r0, show (2 : ℝ) ^ (128 : ℤ) = 2 ^ 128 by norm_num]; exact c.le)
    rwa [show (2 : ℝ) ^ ((128 : ℤ) - 23) = 2 ^ 105 by norm_num] at this
  refine le_trans (abs_le.2 ⟨?_, ?_⟩) u'
  · linarith only [h2, show (2 : ℝ) ^ 104 + 2 ^ 103 ≤ 2 ^ 105 by norm_num]
  · linarith only [c, show (0 : ℝ) < 2 ^ 105 by positivity, show (0 : ℝ) < 2 ^ 104 by positivity]

/-- `2^t` against `2^X` for `t` next to `X`, both of moderate size. -/
private theorem two_near {t X : ℝ} (h : |t - X| ≤ 200 / 2 ^ 45) :
    |(2 : ℝ) ^ t - (2 : ℝ) ^ X| ≤ (2 : ℝ) ^ X * (141 / 2 ^ 45 * 2) := by
  have n := Fast.pow_near (d := t - X) (h.trans (by norm_num))
  have p := Mathri.Real.two_rpow_pos X
  have q : (2 : ℝ) ^ t - (2 : ℝ) ^ X = (2 : ℝ) ^ X * ((2 : ℝ) ^ (t - X) - 1) := by
    rw [mul_sub, ← Mathri.Real.two_rpow_add, mul_one]; congr 2; ring
  rw [q, abs_mul, abs_of_pos p]
  refine mul_le_mul_of_nonneg_left (n.trans ?_) p.le
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (by norm_num)

private theorem two_neg_ge {d : ℝ} (h : 0 ≤ d) : 1 - d ≤ (2 : ℝ) ^ (-d) := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  have a := Real.add_one_le_exp (Real.log 2 * -d)
  have b := mul_le_mul_of_nonneg_right (show Real.log 2 ≤ 1 by
    linarith only [Real.log_two_lt_d9]) h
  linarith only [a, b]

/-- **The faithful ending** is within `2^p` ulp of `2^X`, for every `p ≥ 0`. -/
theorem pnC_spec (m : Mode) {t : Binary64} {X : ℝ} {p : ℤ} (hp : 0 ≤ p) (ft : Fin64 t)
    (h : |val t - X| ≤ 1 / 2 ^ 45 * |X|) : Close32 (pnC m t) ((2 : ℝ) ^ X) p := by
  obtain ⟨fc, c1, c2, chi, clo, cid⟩ := clampS_spec ft
  unfold pnC
  set tc := clampS t with htc
  obtain ⟨fE, eE⟩ := expM_spec m fc (by linarith only [c1]) (by linarith only [c2])
  set E := expM m tc with hE
  have q0 := Mathri.Real.two_rpow_pos (val tc)
  have X0 := Mathri.Real.two_rpow_pos X
  obtain ⟨E1, E2⟩ := abs_le.1 eE
  have Epos : 0 < val E := by linarith only [E1, q0]
  have hX := abs_le.1 h
  -- `E` against `2^X`, unless the clamp acted
  have mid : -152 ≤ val t → val t ≤ 128 → |val E - (2 : ℝ) ^ X| ≤ (2 : ℝ) ^ X / 2 ^ 36 := by
    intro a b
    have ev := cid a b
    have aX : |X| ≤ 200 := by
      rw [abs_le]
      rcases le_total 0 X with s | s
      · rw [abs_of_nonneg s] at hX; exact ⟨by linarith only [s], by linarith only [hX.1, b, s]⟩
      · rw [abs_of_nonpos s] at hX; exact ⟨by linarith only [hX.2, a, s], by linarith only [s]⟩
    have n := two_near (t := val t) (X := X) (h.trans (by linarith only [aX]))
    rw [← ev] at n
    obtain ⟨n1, n2⟩ := abs_le.1 n
    rw [abs_le]
    constructor <;> linarith only [n1, n2, E1, E2, X0]
  have T : (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 126 := by rw [zpow_neg, one_div]; norm_num
  have V : Fin64 (f64w wTiny) ∧ val (f64w wTiny) = 1 / 2 ^ 126 := by
    have := cst (w := wTiny) (q := 1 / 2 ^ 126) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; push_cast; rfl⟩
  have Z : Fin64 (f64w 0) ∧ val (f64w 0) = 0 := by
    have := cst (w := 0) (q := 0) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have M : Fin64 (f64w wM126) ∧ val (f64w wM126) = -126 - 1 / 2 ^ 30 := by
    have := cst (w := wM126) (q := -126 - 1 / 2 ^ 30) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; push_cast; ring⟩
  unfold rndC
  by_cases low : tc < f64w wM126
  · -- subnormal: `E + 2^-126`, and the bias of one exponent more
    have tl := (lt_iff fc M.1).1 low
    rw [M.2] at tl
    rw [ite_eq_left low, ite_eq_left low]
    have t128 : val t ≤ 128 := by
      by_contra g
      have := chi (not_le.1 g).le
      linarith only [this, tl]
    have pe : (2 : ℝ) ^ val tc ≤ 1 / 2 ^ 126 * (1 - 1 / 2 ^ 31) := by
      have a : (2 : ℝ) ^ val tc ≤ 2 ^ (-126 - 1 / 2 ^ 30 : ℝ) := Mathri.Real.two_rpow_le tl.le
      have b : (2 : ℝ) ^ (-126 - 1 / 2 ^ 30 : ℝ) =
          2 ^ ((-126 : ℤ) : ℝ) * 2 ^ (-(1 / 2 ^ 30) : ℝ) := by
        rw [← Mathri.Real.two_rpow_add]; congr 1; push_cast; ring
      have c : (2 : ℝ) ^ (-(1 / 2 ^ 30) : ℝ) ≤ 1 - 1 / 2 ^ 31 := by
        have n := Fast.pow_near (d := -(1 / 2 ^ 30 : ℝ)) (by rw [abs_neg, abs_of_pos (by positivity)]; norm_num)
        have l : (2 : ℝ) ^ (-(1 / 2 ^ 30) : ℝ) = Real.exp (-(1 / 2 ^ 30) * Real.log 2) := by
          rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
        have l2 := Real.log_two_gt_d9
        have e := Real.abs_exp_sub_one_sub_id_le (x := -(1 / 2 ^ 30) * Real.log 2) (by
          rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 30),
            abs_of_pos (Real.log_pos (by norm_num))]
          have := Real.log_two_lt_d9
          linarith only [this])
        have l3 := Real.log_two_lt_d9
        rw [l]
        have e' := (abs_le.1 e).2
        have s : (-(1 / 2 ^ 30) * Real.log 2) ^ 2 ≤ (1 / 2 ^ 30) ^ 2 := by
          rw [neg_mul, neg_sq]
          exact pow_le_pow_left₀ (by positivity) (by
            have := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith only [l3])
              (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 30)
            rwa [mul_one] at this) 2
        have m1 := mul_le_mul_of_nonneg_left (show (69 : ℝ) / 100 ≤ Real.log 2 by linarith only [l2])
          (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 30)
        have s2 : (1 / 2 ^ 30 : ℝ) ^ 2 ≤ 1 / 2 ^ 40 := by norm_num
        have s3 : (1 : ℝ) / 2 ^ 31 + 1 / 2 ^ 40 ≤ 69 / 100 * (1 / 2 ^ 30) := by norm_num
        linarith only [e', s, s2, s3, m1]
      rw [b, Mathri.Real.two_rpow_int, T] at a
      exact a.trans (mul_le_mul_of_nonneg_left c (by positivity))
    have Es : val E ≤ 1 / 2 ^ 126 * (1 - 1 / 2 ^ 32) := by
      have := mul_le_mul_of_nonneg_left pe (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 45)
      have n : (1 + 1 / 2 ^ 45 : ℝ) * (1 / 2 ^ 126 * (1 - 1 / 2 ^ 31)) ≤
          1 / 2 ^ 126 * (1 - 1 / 2 ^ 32) := by norm_num
      linarith only [E2, this, n]
    have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    have s1 : val E + val (f64w wTiny) ≤ 1 := by
      rw [V.2]
      have : (1 : ℝ) / 2 ^ 126 * (1 - 1 / 2 ^ 32) + 1 / 2 ^ 126 ≤ 1 := by norm_num
      linarith only [Es, this]
    have s0 : 0 ≤ val E + val (f64w wTiny) := by
      rw [V.2]; exact add_nonneg Epos.le (by positivity)
    obtain ⟨fv, ev⟩ := addM_err m fE V.1 (by rw [abs_of_nonneg s0]; exact s1.trans big)
    set v := add64M m E (f64w wTiny) with hv
    have ev' : |val v - (val E + 1 / 2 ^ 126)| ≤ 1 / 2 ^ 170 := by
      have e2 : |val E + val (f64w wTiny)| ≤ 1 / 2 ^ 125 * 1 := by
        rw [abs_of_nonneg s0, V.2]
        have : (1 : ℝ) / 2 ^ 126 * (1 - 1 / 2 ^ 32) + 1 / 2 ^ 126 ≤ 1 / 2 ^ 125 * 1 := by norm_num
        linarith only [Es, this]
      have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
      have hη : 2 * η ≤ 1 / 2 ^ 200 := by
        have : (η : ℝ) ≤ 1 / 2 ^ 201 := by
          unfold η
          rw [one_div, ← zpow_natCast, ← zpow_neg]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        linarith only [this]
      rw [hu] at ev
      rw [V.2] at ev e2
      have m1 := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
      have n : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 125 * 1) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 170 := by norm_num
      change |val v - (val E + 1 / 2 ^ 126)| ≤ _ at ev
      linarith only [ev, m1, hη, n]
    have vlo : (1 : ℝ) / 2 ^ 126 ≤ val v := by
      have g : OnGrid (1 / 2 ^ 126 : ℝ) := V.2 ▸ onGrid_val V.1
      have g2 : OnGrid (1 : ℝ) := by
        have := onGrid_int 1 (by norm_num)
        rwa [Int.cast_one] at this
      obtain ⟨-, vr⟩ := addM_spec m fE V.1 (by rw [abs_of_nonneg s0]; exact s1.trans big)
      have := (roundAtM_between m g g2 (z := val E + val (f64w wTiny))
        (by rw [V.2]; linarith only [Epos]) s1).1
      exact this.trans_eq vr.symm
    have vpos : 0 < val v := lt_of_lt_of_le (by positivity) vlo
    obtain ⟨b63, vw⟩ := bits_of_pos fv vpos
    set A := ExecFloat.Binary.toNatBits v with hA
    have A1 : 897 * 2 ^ 52 ≤ A := by
      have := word_ge (v := v) (w := 897 * 2 ^ 52) (q := 1 / 2 ^ 126) (by decide +kernel)
        (by norm_num) vw (by push_cast; exact vlo)
      exact this
    have vhi : val v ≤ 1 / 2 ^ 126 * (2 - 1 / 2 ^ 33) := by
      have := (abs_le.1 ev').2
      have n : (1 : ℝ) / 2 ^ 126 * (1 - 1 / 2 ^ 32) + 1 / 2 ^ 126 + 1 / 2 ^ 170 ≤
          1 / 2 ^ 126 * (2 - 1 / 2 ^ 33) := by norm_num
      linarith only [this, Es, n]
    have A2 : A ≤ 898 * 2 ^ 52 - 2 ^ 19 := by
      have := word_le (v := v) (w := 898 * 2 ^ 52 - 2 ^ 19) (q := 1 / 2 ^ 126 * (2 - 1 / 2 ^ 33))
        (by decide +kernel) (by norm_num) vw (by push_cast; exact vhi)
      exact this
    have W := rndWF_wordN (v := v) A1 b63
    set N0 := (A + 0xfffffff + A / 2 ^ 29 % 2 - 896 * 2 ^ 52) / 2 ^ 29 with hN0
    have n0 : (wordN (BitVec.ofNat 64 A) (BitVec.ofNat 64 (896 * 2 ^ 52))).toNat = N0 := by
      rw [wordN_toNat b63 (by omega) (by norm_num), Nat.mod_eq_of_lt (by omega)]
    have N0b : 2 ^ 23 ≤ N0 ∧ N0 ≤ 2 ^ 24 := by omega
    have n1 : (wordN (BitVec.ofNat 64 A) 0x3810000000000000#64).toNat = N0 - 2 ^ 23 := by
      rw [show (0x3810000000000000#64 : BitVec 64) = BitVec.ofNat 64 (897 * 2 ^ 52) by decide,
        wordN_toNat b63 (by omega) (by norm_num), Nat.mod_eq_of_lt (by omega),
        show 897 * 2 ^ 52 = 896 * 2 ^ 52 + 2 ^ 29 * 2 ^ 23 by norm_num, ← Nat.sub_sub,
        Nat.sub_mul_div]
    rw [n0] at W
    rw [n1]
    obtain ⟨-, w0v⟩ := low_word (N := N0) N0b.2
    obtain ⟨f1, w1v⟩ := low_word (N := N0 - 2 ^ 23) (by omega)
    have w10 : F32.val (ExecFloat.Binary.ofNatBits (N0 - 2 ^ 23) : Binary32) =
        F32.val (F32.rndWF v) - 1 / 2 ^ 126 := by
      rw [W, w0v, w1v, Nat.cast_sub N0b.1, sub_mul,
        show ((2 ^ 23 : ℕ) : ℝ) * 2 ^ (-149 : ℤ) = 1 / 2 ^ 126 by
          rw [zpow_neg]; norm_num]
    -- `F = 2^-126 + 2^X`
    have XE : |val E - (2 : ℝ) ^ X| ≤ 1 / 2 ^ 126 / 2 ^ 26 * (101 / 100) ∧
        (2 : ℝ) ^ X ≤ 1 / 2 ^ 126 * (1 - 1 / 2 ^ 34) := by
      rcases le_or_gt (-152 : ℝ) (val t) with a | a
      · have md := mid a t128
        obtain ⟨m1, m2⟩ := abs_le.1 md
        have xs : (2 : ℝ) ^ X ≤ 1 / 2 ^ 126 * (1 - 1 / 2 ^ 34) := by
          have h1 : (2 : ℝ) ^ X * (1 - 1 / 2 ^ 36) ≤ 1 / 2 ^ 126 * (1 - 1 / 2 ^ 32) := by
            linarith only [m1, Es]
          have n : (1 : ℝ) / 2 ^ 126 * (1 - 1 / 2 ^ 32) ≤
              1 / 2 ^ 126 * (1 - 1 / 2 ^ 34) * (1 - 1 / 2 ^ 36) := by norm_num
          exact le_of_mul_le_mul_right (h1.trans n) (by norm_num)
        refine ⟨md.trans ?_, xs⟩
        have : (1 : ℝ) / 2 ^ 126 * (1 - 1 / 2 ^ 34) / 2 ^ 36 ≤
            1 / 2 ^ 126 / 2 ^ 26 * (101 / 100) := by norm_num
        exact (div_le_div_of_nonneg_right xs (by positivity)).trans this
      · have tv := clo a.le
        have Xs : X ≤ -151 := by
          have : X ≤ 0 := by
            by_contra g
            rw [abs_of_pos (not_le.1 g)] at hX
            linarith only [hX.1, a, not_le.1 g]
          rw [abs_of_nonpos this] at hX
          linarith only [hX.1, a, this]
        have x1 : (2 : ℝ) ^ X ≤ 1 / 2 ^ 151 := by
          have := Mathri.Real.two_rpow_le Xs
          rwa [show (-151 : ℝ) = ((-151 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int,
            zpow_neg, ← one_div] at this
        have e1 : val E ≤ 1 / 2 ^ 151 := by
          rw [tv, show (-152 : ℝ) = ((-152 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int,
            zpow_neg, ← one_div] at E2
          have n : (1 : ℝ) / 2 ^ (152 : ℤ) + 1 / 2 ^ 45 * (1 / 2 ^ (152 : ℤ)) ≤ 1 / 2 ^ 151 := by
            norm_num
          linarith only [E2, n]
        refine ⟨?_, x1.trans (by norm_num)⟩
        have e3 : val E ≤ 1 / 2 ^ 152 * (1 + 1 / 2 ^ 45) := by
          rw [tv, show (-152 : ℝ) = ((-152 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int,
            zpow_neg, ← one_div, show (2 : ℝ) ^ (152 : ℤ) = 2 ^ 152 by norm_num] at E2
          linarith only [E2]
        have e4 : 1 / 2 ^ 152 * (1 - 1 / 2 ^ 45) ≤ val E := by
          rw [tv, show (-152 : ℝ) = ((-152 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int,
            zpow_neg, ← one_div, show (2 : ℝ) ^ (152 : ℤ) = 2 ^ 152 by norm_num] at E1
          linarith only [E1]
        have n2 : (1 : ℝ) / 2 ^ 152 * (1 + 1 / 2 ^ 45) ≤ 1 / 2 ^ 126 / 2 ^ 26 * (101 / 100) := by
          norm_num
        have n3 : (1 : ℝ) / 2 ^ 151 - 1 / 2 ^ 152 * (1 - 1 / 2 ^ 45) ≤
            1 / 2 ^ 126 / 2 ^ 26 * (101 / 100) := by norm_num
        rw [abs_le]
        constructor
        · linarith only [x1, e4, n3]
        · linarith only [X0, e3, n2]
    set F := 1 / 2 ^ 126 + (2 : ℝ) ^ X with hF
    have F0 : 0 < F := by positivity
    have faith := F32.rndWF_faithful (K := v) (F := F) fv (by
      rw [abs_of_pos vpos]
      exact vhi.trans (by norm_num)) (by
      rw [abs_of_pos F0, show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by rw [zpow_neg, one_div]; norm_num]
      have t1 := abs_sub_le (val v) (val E + 1 / 2 ^ 126) F
      have t2 : |val E + 1 / 2 ^ 126 - F| = |val E - (2 : ℝ) ^ X| := by
        rw [hF]; congr 1; ring
      have n : (1 : ℝ) / 2 ^ 170 + 1 / 2 ^ 126 / 2 ^ 26 * (101 / 100) ≤
          1 / 2 ^ 25 * (1 / 2 ^ 126) := by norm_num
      have m1 := mul_le_mul_of_nonneg_left (show 1 / 2 ^ 126 ≤ F by rw [hF]; linarith only [X0])
        (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 25)
      linarith only [t1, t2, ev', XE.1, n, m1])
    have uF : F32.ulp F ≤ (2 : ℝ) ^ (-149 : ℤ) := by
      have := F32.ulp_le_pow (v := F) (E := -126) F0.ne' (by
        rw [abs_of_pos F0, show (2 : ℝ) ^ ((-126 : ℤ) + 1) = 1 / 2 ^ 125 by
          rw [show (-126 : ℤ) + 1 = -125 by norm_num, zpow_neg, one_div]; norm_num]
        have n : (1 : ℝ) / 2 ^ 126 + 1 / 2 ^ 126 * (1 - 1 / 2 ^ 34) < 1 / 2 ^ 125 := by norm_num
        linarith only [XE.2, n, hF]) le_rfl
      rwa [show (-126 : ℤ) - 23 = -149 by norm_num] at this
    refine close_of hp f1 ?_
    have d : F32.val (ExecFloat.Binary.ofNatBits (N0 - 2 ^ 23) : Binary32) - (2 : ℝ) ^ X =
        F32.val (F32.rndWF v) - F := by rw [w10, hF]; ring
    rw [d]
    exact faith.2.trans (uF.trans (ulp_low _))
  · -- not low: no offset
    have tl := mt (lt_iff fc M.1).2 low
    rw [M.2, not_lt] at tl
    rw [ite_eq_right low, ite_eq_right low]
    have big : (2 : ℝ) ^ 200 ≤ 2 ^ (1023 : ℤ) := by
      rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have q1 : (2 : ℝ) ^ val tc ≤ 2 ^ 128 := by
      have := Mathri.Real.two_rpow_le c2
      rwa [show (128 : ℝ) = ((128 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int,
        show (2 : ℝ) ^ (128 : ℤ) = 2 ^ 128 by norm_num] at this
    have Eb : val E ≤ 2 ^ 128 * (1 + 1 / 2 ^ 45) := by linarith only [E2, q1]
    have q2 : 1 / 2 ^ 126 * (1 - 1 / 2 ^ 29) ≤ (2 : ℝ) ^ val tc := by
      have a := Mathri.Real.two_rpow_le tl
      have b : (2 : ℝ) ^ (-126 - 1 / 2 ^ 30 : ℝ) =
          2 ^ ((-126 : ℤ) : ℝ) * 2 ^ (-(1 / 2 ^ 30) : ℝ) := by
        rw [← Mathri.Real.two_rpow_add]; congr 1; push_cast; ring
      have T : (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 126 := by rw [zpow_neg, one_div]; norm_num
      rw [b, Mathri.Real.two_rpow_int, T] at a
      have c : 1 - 1 / 2 ^ 29 ≤ (2 : ℝ) ^ (-(1 / 2 ^ 30) : ℝ) :=
        le_trans (by norm_num) (two_neg_ge (by positivity))
      exact (mul_le_mul_of_nonneg_left c (by positivity)).trans a
    have Elo : 1 / 2 ^ 126 * (1 - 1 / 2 ^ 28) ≤ val E := by
      have m1 := mul_le_mul_of_nonneg_left q2 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 45)
      have n : 1 / 2 ^ 126 * (1 - 1 / 2 ^ 28) ≤
          (1 - 1 / 2 ^ 45 : ℝ) * (1 / 2 ^ 126 * (1 - 1 / 2 ^ 29)) := by norm_num
      linarith only [E1, m1, n]
    have s : |val E + val (f64w 0)| ≤ 2 ^ (1023 : ℤ) := by
      rw [Z.2, add_zero, abs_of_pos Epos]
      exact (Eb.trans (by norm_num)).trans big
    obtain ⟨fv, ev⟩ := addM_exact m fE Z.1 s (by rw [Z.2, add_zero]; exact onGrid_val fE)
    rw [Z.2, add_zero] at ev
    set v := add64M m E (f64w 0) with hv
    change val v = val E at ev
    have vpos : 0 < val v := by rw [ev]; exact Epos
    obtain ⟨b63, vw⟩ := bits_of_pos fv vpos
    set A := ExecFloat.Binary.toNatBits v with hA
    rw [show (0x3800000000000000#64 : BitVec 64) = BitVec.ofNat 64 (896 * 2 ^ 52) by decide]
    have Alo : 897 * 2 ^ 52 - 2 ^ 25 ≤ A := by
      have := word_ge (v := v) (w := 897 * 2 ^ 52 - 2 ^ 25) (q := 1 / 2 ^ 126 * (1 - 1 / 2 ^ 28))
        (by decide +kernel) (by norm_num) vw (by push_cast; rw [ev]; exact Elo)
      exact this
    have Ahi : A ≤ 0x47f0000000400000 := by
      have := word_le (v := v) (w := 0x47f0000000400000) (q := 2 ^ 128 * (1 + 1 / 2 ^ 30))
        (by decide +kernel) (by norm_num) vw (by
          push_cast; rw [ev]; exact Eb.trans (by norm_num))
      exact this
    set N0 := (A + 0xfffffff + A / 2 ^ 29 % 2 - 896 * 2 ^ 52) / 2 ^ 29 with hN0
    have n0 : (wordN (BitVec.ofNat 64 A) (BitVec.ofNat 64 (896 * 2 ^ 52))).toNat = N0 := by
      rw [wordN_toNat b63 (by omega) (by norm_num), Nat.mod_eq_of_lt (by omega)]
    rw [n0]
    -- the real `2^X` next to `E` or past it
    have Xc : (128 ≤ val t ∧ 2 ^ 128 * (1 - 1 / 2 ^ 35) ≤ (2 : ℝ) ^ X) ∨
        (-152 ≤ val t ∧ val t ≤ 128 ∧ |val E - (2 : ℝ) ^ X| ≤ (2 : ℝ) ^ X / 2 ^ 36) := by
      rcases le_or_gt 128 (val t) with a | a
      · refine .inl ⟨a, ?_⟩
        have Xl : 128 - 1 / 2 ^ 37 ≤ X := by
          have X1 : 0 ≤ X := by
            by_contra g
            rw [abs_of_neg (not_le.1 g)] at hX
            linarith only [hX.2, a, not_le.1 g]
          rw [abs_of_nonneg X1] at hX
          have h1 := hX.2
          have : (128 - 1 / 2 ^ 37 : ℝ) * (1 + 1 / 2 ^ 45) ≤ 128 := by norm_num
          exact le_of_mul_le_mul_right (by linarith only [h1, a, this]) (by positivity : (0 : ℝ) < 1 + 1 / 2 ^ 45)
        have l := Mathri.Real.two_rpow_le Xl
        have b : (2 : ℝ) ^ (128 - 1 / 2 ^ 37 : ℝ) = 2 ^ ((128 : ℤ) : ℝ) * 2 ^ (-(1 / 2 ^ 37) : ℝ) := by
          rw [← Mathri.Real.two_rpow_add]; congr 1
        rw [b, Mathri.Real.two_rpow_int, show (2 : ℝ) ^ (128 : ℤ) = 2 ^ 128 by norm_num] at l
        have c : 1 - 1 / 2 ^ 35 ≤ (2 : ℝ) ^ (-(1 / 2 ^ 37) : ℝ) :=
          le_trans (by norm_num) (two_neg_ge (by positivity))
        exact (mul_le_mul_of_nonneg_left c (by positivity)).trans l
      · have t152 : -152 ≤ val t := by
          by_contra g
          have := clo (not_le.1 g).le
          linarith only [this, tl, show (-152 : ℝ) < -126 - 1 / 2 ^ 30 by norm_num]
        exact .inr ⟨t152, a.le, mid t152 a.le⟩
    rcases le_or_gt (val v) (2 ^ 128 - 2 ^ 104) with vm | vm
    · rcases le_or_gt (1 / 2 ^ 126) (val v) with vn | vn
      · -- the normal range
        have A1 : 897 * 2 ^ 52 ≤ A := by
          have := word_ge (v := v) (w := 897 * 2 ^ 52) (q := 1 / 2 ^ 126) (by decide +kernel)
            (by norm_num) vw (by push_cast; exact vn)
          exact this
        have W := rndWF_wordN (v := v) A1 b63
        rw [n0] at W
        rw [← W]
        have XE : |val E - (2 : ℝ) ^ X| ≤ (2 : ℝ) ^ X / 2 ^ 30 := by
          rcases Xc with ⟨a, -⟩ | ⟨-, -, c⟩
          · -- `t ≥ 128` puts `v` past the largest finite float
            exfalso
            have tv := chi a
            rw [tv, show (128 : ℝ) = ((128 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int,
              show (2 : ℝ) ^ (128 : ℤ) = 2 ^ 128 by norm_num] at E1
            have n : (2 : ℝ) ^ 128 - 2 ^ 104 < 2 ^ 128 - 1 / 2 ^ 45 * 2 ^ 128 := by norm_num
            linarith only [E1, n, vm, ev]
          · exact c.trans (div_le_div_of_nonneg_left X0.le (by positivity) (by norm_num))
        have faith := F32.rndWF_faithful (K := v) (F := (2 : ℝ) ^ X) fv (by
          rw [abs_of_pos vpos]
          exact vm.trans (by norm_num)) (by
          rw [abs_of_pos X0, ev, show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by
            rw [zpow_neg, one_div]; norm_num]
          refine XE.trans ?_
          have := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ^ 30 ≤ 1 / 2 ^ 25 by norm_num) X0.le
          rwa [mul_one_div, mul_comm] at this
          )
        exact close_of hp faith.1 faith.2
      · -- just under `2^-126`: rounds up to it
        have A2 : A < 897 * 2 ^ 52 := by
          have := word_le (v := v) (w := 897 * 2 ^ 52) (q := 1 / 2 ^ 126) (by decide +kernel)
            (by norm_num) vw (by push_cast; exact vn.le)
          rcases lt_or_eq_of_le this with c | c
          · exact c
          exfalso
          have o := cst (w := 897 * 2 ^ 52) (q := 1 / 2 ^ 126) (by decide +kernel)
          have b : ExecFloat.Binary.toNatBits (f64w (897 * 2 ^ 52)) = 897 * 2 ^ 52 :=
            toNatBits_ofNatBits64 _ (by norm_num)
          have w := val_eq_wordVal o.1 (b.trans_lt (by norm_num))
          rw [b, o.2, ← c, ← vw] at w
          push_cast at w
          exact vn.ne w.symm
        have N : N0 = 2 ^ 23 := by omega
        obtain ⟨f1, w1v⟩ := low_word (N := N0) (by omega)
        have w2 : F32.val (ExecFloat.Binary.ofNatBits N0 : Binary32) = 1 / 2 ^ 126 := by
          rw [w1v, N, zpow_neg]; norm_num
        refine close_of hp f1 (le_trans ?_ (ulp_low _))
        rw [w2, zpow_neg]
        have XE : |val E - (2 : ℝ) ^ X| ≤ (2 : ℝ) ^ X / 2 ^ 30 := by
          rcases Xc with ⟨a, -⟩ | ⟨-, -, c⟩
          · exfalso
            have tv := chi a
            rw [tv, show (128 : ℝ) = ((128 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int,
              show (2 : ℝ) ^ (128 : ℤ) = 2 ^ 128 by norm_num] at E1
            have n : (1 : ℝ) / 2 ^ 126 < 2 ^ 128 - 1 / 2 ^ 45 * 2 ^ 128 := by norm_num
            linarith only [E1, n, vn, ev]
          · exact c.trans (div_le_div_of_nonneg_left X0.le (by positivity) (by norm_num))
        obtain ⟨x1, x2⟩ := abs_le.1 XE
        rw [ev] at vn
        have xs : (2 : ℝ) ^ X ≤ 1 / 2 ^ 126 * (1 + 1 / 2 ^ 28) := by
          have h1 : (2 : ℝ) ^ X * (1 - 1 / 2 ^ 30) ≤ 1 / 2 ^ 126 := by linarith only [x1, vn]
          have n : (1 : ℝ) / 2 ^ 126 ≤ 1 / 2 ^ 126 * (1 + 1 / 2 ^ 28) * (1 - 1 / 2 ^ 30) := by
            norm_num
          exact le_of_mul_le_mul_right (h1.trans n) (by norm_num)
        have n : (1 : ℝ) / 2 ^ 126 * (1 / 2 ^ 27) ≤ (2 ^ 149)⁻¹ := by norm_num
        have n2 : (1 : ℝ) / 2 ^ 126 * (1 + 1 / 2 ^ 28) / 2 ^ 30 + 1 / 2 ^ 126 * (1 / 2 ^ 28) ≤
            1 / 2 ^ 126 * (1 / 2 ^ 27) := by norm_num
        have n3 : (2 : ℝ) ^ X / 2 ^ 30 ≤ 1 / 2 ^ 126 * (1 + 1 / 2 ^ 28) / 2 ^ 30 :=
          div_le_div_of_nonneg_right xs (by positivity)
        have n4 : (1 : ℝ) / 2 ^ 126 - 1 / 2 ^ 126 * (1 / 2 ^ 28) = 1 / 2 ^ 126 * (1 - 1 / 2 ^ 28) := by
          ring
        rw [abs_le]
        have ng : (0 : ℝ) ≤ 1 / 2 ^ 126 * (1 / 2 ^ 28) := by positivity
        constructor
        · linarith only [xs, n, show (1 : ℝ) / 2 ^ 126 * (1 + 1 / 2 ^ 28) - 1 / 2 ^ 126 =
            1 / 2 ^ 126 * (1 / 2 ^ 28) by ring,
            show (1 : ℝ) / 2 ^ 126 * (1 / 2 ^ 28) ≤ 1 / 2 ^ 126 * (1 / 2 ^ 27) by norm_num]
        · linarith only [x2, vn, Elo, n, n2, n3, n4, ng]
    · -- past the largest finite float
      have A1 : 0x47efffffe0000000 ≤ A := by
        have := word_ge (v := v) (w := 0x47efffffe0000000) (q := 2 ^ 128 - 2 ^ 104)
          (by decide +kernel) (by norm_num) vw (by push_cast; exact vm.le)
        exact this
      have Nb : 0x7f7fffff ≤ N0 ∧ N0 ≤ 0x7f800000 := by omega
      have lo : 2 ^ 128 - 2 ^ 104 - 2 ^ 103 ≤ (2 : ℝ) ^ X := by
        rcases Xc with ⟨-, c⟩ | ⟨-, -, c⟩
        · exact le_trans (by norm_num) c
        have x2 := (abs_le.1 (c.trans (div_le_div_of_nonneg_left X0.le (by positivity)
          (show (2 : ℝ) ^ 30 ≤ 2 ^ 36 by norm_num)))).2
        rw [← ev] at x2
        have h1 : (2 : ℝ) ^ 128 - 2 ^ 104 ≤ (2 : ℝ) ^ X * (1 + 1 / 2 ^ 30) := by
          linarith only [x2, vm]
        have n : (2 ^ 128 - 2 ^ 104 - 2 ^ 103 : ℝ) * (1 + 1 / 2 ^ 30) ≤ 2 ^ 128 - 2 ^ 104 := by
          norm_num
        exact le_of_mul_le_mul_right (n.trans h1) (by norm_num)
      rcases Nat.lt_or_ge N0 0x7f800000 with g | g
      swap
      · rw [show N0 = 0x7f800000 by omega]
        exact inf_close hp lo
      rw [show N0 = 0x7f7fffff by omega]
      refine max_close hp lo ?_
      have Av : val v ≤ 2 ^ 128 * (1 - 1 / 2 ^ 26) := by
        by_contra c
        have := word_ge (v := v) (w := 0x47effffff8000000) (q := 2 ^ 128 * (1 - 1 / 2 ^ 26))
          (by decide +kernel) (by norm_num) vw (by push_cast; exact (not_le.1 c).le)
        rw [← hA] at this
        omega
      rcases Xc with ⟨a, -⟩ | ⟨-, -, c⟩
      · exfalso
        have tv := chi a
        rw [tv, show (128 : ℝ) = ((128 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int,
          show (2 : ℝ) ^ (128 : ℤ) = 2 ^ 128 by norm_num] at E1
        have n : (2 : ℝ) ^ 128 * (1 - 1 / 2 ^ 26) < 2 ^ 128 - 1 / 2 ^ 45 * 2 ^ 128 := by norm_num
        linarith only [E1, n, Av, ev]
      have x1 := (abs_le.1 (c.trans (div_le_div_of_nonneg_left X0.le (by positivity)
        (show (2 : ℝ) ^ 30 ≤ 2 ^ 36 by norm_num)))).1
      rw [← ev] at x1
      have h1 : (2 : ℝ) ^ X * (1 - 1 / 2 ^ 30) ≤ 2 ^ 128 := by
        linarith only [x1, Av, show (2 : ℝ) ^ 128 * (1 - 1 / 2 ^ 26) ≤ 2 ^ 128 by norm_num]
      have n : (2 : ℝ) ^ 128 ≤ (2 ^ 128 + 2 ^ 103) * (1 - 1 / 2 ^ 30) := by norm_num
      exact le_of_mul_le_mul_right (h1.trans n) (by norm_num)

/-! ## The correctly rounded ending -/

private theorem near_range {t : Binary64} (ft : Fin64 t) (h : nearW t = true) :
    1 / 2 ^ 30 ≤ |val t| ∧ |val t| < 125 := by
  have hb := toNatBits_lt64 t
  set n := ExecFloat.Binary.toNatBits t % 2 ^ 63 with hn
  have e : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) &&& 0x7fffffffffffffff#64).toNat = n := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
      show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have r : 0x3e10000000000000 ≤ n ∧ n < 0x405f400000000000 := by
    have h := of_decide_eq_true h
    rw [BitVec.toNat_sub, e, show (0x3e10000000000000#64).toNat = 0x3e10000000000000 from rfl,
      show (0x024f400000000000#64).toNat = 0x024f400000000000 from rfl] at h
    have : n < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
    omega
  have av : |val t| = F64.wordVal n := by
    rw [← F64.val_abs ft, val_eq_wordVal (F64.abs_fin ft) (by rw [F64.toNatBits_abs64]; omega),
      F64.toNatBits_abs64]
  have w : ∀ (c : ℕ) (q : ℚ), decodes c q = true → c < 2 ^ 63 → F64.wordVal c = q := by
    intro c q d hc
    obtain ⟨f, v⟩ := cst d
    have b : ExecFloat.Binary.toNatBits (f64w c) = c := toNatBits_ofNatBits64 c (by omega)
    have := val_eq_wordVal f (b.trans_lt hc)
    rw [b, v] at this
    exact this.symm
  have l := w 0x3e10000000000000 (1 / 2 ^ 30) (by decide +kernel) (by norm_num)
  have u := w 0x405f400000000000 125 (by decide +kernel) (by norm_num)
  rw [av]
  constructor
  · rcases lt_or_eq_of_le r.1 with c | c
    · have := F64.wordVal_lt c
      rw [l] at this; push_cast at this; exact this.le
    · rw [← c, l]; push_cast; rfl
  · have := F64.wordVal_lt r.2
    rw [u] at this; push_cast at this; exact this

/-- **The correctly rounded ending** is NaN, or what `crM` gives. -/
theorem crC_eq (m : Mode) (fb : Binary32) {t : Binary64} (ft : Fin64 t)
    (hb : |val t| ≤ 2 ^ 150) :
    ExecFloat.Binary.isNaN (crC m fb t) = true ∨ crC m fb t = crM m (f64w wOne) fb t := by
  unfold crC
  by_cases hn : nearW t = true
  swap
  · rw [ite_eq_right hn]
    unfold farW crM
    by_cases a : mul64M m t t < f64w wSqT
    swap
    · rw [ite_eq_right a, ite_eq_right a]
      by_cases b : t < f64w wOvf
      swap
      · have c : ¬ t < f64w wUnd := by
          intro c
          have u := und_val
          have o := ovf_val
          have c' := (lt_iff ft u.1).1 c
          have b' := mt (lt_iff ft o.1).2 b
          rw [u.2] at c'; rw [o.2, not_lt] at b'
          linarith only [c', b', show (-150 - 1 / 2 ^ 6 : ℝ) < 128 + 1 / 2 ^ 6 by norm_num]
        rw [ite_eq_right c, ite_eq_right b, ite_eq_right b]
        exact .inr rfl
      by_cases c : t < f64w wUnd
      · rw [ite_eq_left c, ite_eq_left b, ite_eq_left c]; exact .inr rfl
      rw [ite_eq_right c, ite_eq_left b]
      left
      cases m <;> decide +kernel
    · -- tiny `t`
      have ts : |val t| ≤ 1 := by
        by_contra g
        have g := (not_le.1 g).le
        have s : (1 : ℝ) ≤ val t * val t := by
          rw [← abs_mul_abs_self]; nlinarith only [g]
        have S : Fin64 (f64w wSqT) ∧ val (f64w wSqT) = 1 / 2 ^ 60 := by
          have := cst (w := wSqT) (q := 1 / 2 ^ 60) (by decide +kernel)
          exact ⟨this.1, by rw [this.2]; push_cast; rfl⟩
        have gint : ∀ k : ℕ, k ≤ 300 → OnGrid ((2 : ℝ) ^ k) := by
          intro k hk
          have := onGrid_of_int 1 (k : ℤ) (by norm_num) (by omega)
          rwa [Int.cast_one, one_mul, zpow_natCast] at this
        have s2 : val t * val t ≤ 2 ^ 300 := by
          rw [← abs_mul_abs_self]
          have := mul_le_mul hb hb (abs_nonneg _) (by positivity)
          rwa [← pow_add] at this
        have big : (2 : ℝ) ^ 300 ≤ 2 ^ (1023 : ℤ) := by
          rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
          exact pow_le_pow_right₀ (by norm_num) (by norm_num)
        obtain ⟨f, v⟩ := mulM_spec m ft ft (by
          rw [abs_of_nonneg (mul_self_nonneg _)]; exact s2.trans big)
        have l := (roundAtM_between m (gint 0 (by norm_num)) (gint 300 le_rfl)
          (by rwa [pow_zero]) s2).1
        rw [pow_zero] at l
        have a' := (lt_iff f S.1).1 a
        rw [S.2, show val (mul64M m t t) = _ from v] at a'
        linarith only [a', l, show (1 : ℝ) / 2 ^ 60 < 1 by norm_num]
      have u := und_val
      have o := ovf_val
      have c : ¬ t < f64w wUnd := by
        intro c
        have c' := (lt_iff ft u.1).1 c
        rw [u.2] at c'
        linarith only [c', (abs_le.1 ts).1, show (-150 - 1 / 2 ^ 6 : ℝ) < -1 by norm_num]
      have b : t < f64w wOvf := by
        rw [lt_iff ft o.1, o.2]
        exact lt_of_le_of_lt (abs_le.1 ts).2 (by norm_num)
      rw [ite_eq_right c, ite_eq_left b, ite_eq_left a, ite_eq_left a]
      right
      split_ifs <;> rfl
  -- near: the conditions of `crM` hold
  rw [ite_eq_left hn]
  right
  obtain ⟨r1, r2⟩ := near_range ft hn
  obtain ⟨r3, r4⟩ := abs_le.1 r2.le
  obtain ⟨fE, eE⟩ := expM_spec m ft (by linarith only [r3]) (by linarith only [r4])
  set E := expM m t with hE
  have q0 := Mathri.Real.two_rpow_pos (val t)
  have q1 : (2 : ℝ) ^ val t ≤ 2 ^ 125 := by
    have := Mathri.Real.two_rpow_le r4
    rwa [show (125 : ℝ) = ((125 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int,
      show (2 : ℝ) ^ (125 : ℤ) = 2 ^ 125 by norm_num] at this
  have q2 : 1 / 2 ^ 125 ≤ (2 : ℝ) ^ val t := by
    have := Mathri.Real.two_rpow_le r3
    rwa [show (-125 : ℝ) = ((-125 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int,
      show (2 : ℝ) ^ (-125 : ℤ) = 1 / 2 ^ 125 by rw [zpow_neg, one_div]; norm_num] at this
  obtain ⟨E1, E2⟩ := abs_le.1 eE
  have El : 1 / 2 ^ 125 * (1 - 1 / 2 ^ 45) ≤ val E := by
    have := mul_le_mul_of_nonneg_right q2 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 45)
    linarith only [E1, this]
  have Eu : val E ≤ 2 ^ 125 * (1 + 1 / 2 ^ 45) := by linarith only [E2, q1]
  have big : (2 : ℝ) ^ 200 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have gint : ∀ k : ℕ, k ≤ 200 → OnGrid ((2 : ℝ) ^ k) := by
    intro k hk
    have := onGrid_of_int 1 (k : ℤ) (by norm_num) (by omega)
    rwa [Int.cast_one, one_mul, zpow_natCast] at this
  have c1 : ¬ mul64M m t t < f64w wSqT := by
    have S : Fin64 (f64w wSqT) ∧ val (f64w wSqT) = 1 / 2 ^ 60 := by
      have := cst (w := wSqT) (q := 1 / 2 ^ 60) (by decide +kernel)
      exact ⟨this.1, by rw [this.2]; push_cast; rfl⟩
    have s1 : 1 / 2 ^ 60 ≤ val t * val t := by
      rw [← abs_mul_abs_self]
      have := mul_le_mul r1 r1 (by positivity) (abs_nonneg _)
      linarith only [this, show (1 : ℝ) / 2 ^ 30 * (1 / 2 ^ 30) = 1 / 2 ^ 60 by norm_num]
    have s2 : val t * val t ≤ 2 ^ 20 := by
      rw [← abs_mul_abs_self]
      have := mul_le_mul r2.le r2.le (abs_nonneg _) (by norm_num)
      linarith only [this, show (125 : ℝ) * 125 ≤ 2 ^ 20 by norm_num]
    obtain ⟨f, v⟩ := mulM_spec m ft ft (by
      rw [abs_of_nonneg (mul_self_nonneg _)]
      exact (s2.trans (by norm_num)).trans big)
    have := (roundAtM_between m (S.2 ▸ onGrid_val S.1) (gint 20 (by norm_num)) s1 s2).1
    rw [lt_iff f S.1, S.2, not_lt]
    exact this.trans_eq v.symm
  have c2 : t < f64w wOvf := by
    rw [lt_iff ft ovf_val.1, ovf_val.2]; exact lt_of_le_of_lt r4 (by norm_num)
  have c3 : ¬ t < f64w wUnd := by
    rw [lt_iff ft und_val.1, und_val.2, not_lt]
    linarith only [r3, show (-150 - 1 / 2 ^ 6 : ℝ) ≤ -125 by norm_num]
  have c4 : mul64M m E (f64w wHiE) < f64w wTop := by
    have T : Fin64 (f64w wTop) ∧ val (f64w wTop) = 2 ^ 128 * (1 - 1 / 2 ^ 20) := by
      have := cst (w := wTop) (q := 2 ^ 128 - 2 ^ 108) (by decide +kernel)
      exact ⟨this.1, by rw [this.2]; push_cast; norm_num⟩
    have s0 : 0 ≤ val E * val (f64w wHiE) := by
      rw [hi_val.2]; exact mul_nonneg (le_trans (by positivity) El) (by positivity)
    have s2 : val E * val (f64w wHiE) ≤ 2 ^ 126 := by
      rw [hi_val.2]
      refine (mul_le_mul_of_nonneg_right Eu (by positivity)).trans (by norm_num)
    obtain ⟨f, v⟩ := mulM_spec m fE hi_val.1 (by
      rw [abs_of_nonneg s0]; exact (s2.trans (by norm_num)).trans big)
    have := (roundAtM_between m onGrid_zero (gint 126 (by norm_num)) s0 s2).2
    rw [lt_iff f T.1, T.2]
    exact lt_of_le_of_lt (v.le.trans this) (by norm_num)
  have c5 : ¬ E < f64w wSub := by
    have S : Fin64 (f64w wSub) ∧ val (f64w wSub) = 1 / 2 ^ 126 * (1 + 1 / 2 ^ 20) := by
      have := cst (w := wSub) (q := 1 / 2 ^ 126 * (1 + 1 / 2 ^ 20)) (by decide +kernel)
      exact ⟨this.1, by rw [this.2]; push_cast; rfl⟩
    rw [lt_iff fE S.1, S.2, not_lt]
    exact le_trans (by norm_num) El
  unfold crM
  rw [ite_eq_right c1, ite_eq_left c2, ite_eq_right c3]
  simp only [← hE]
  rw [ite_eq_left c4, ite_eq_right c5]

end Mathri.Pow.F32.Any
