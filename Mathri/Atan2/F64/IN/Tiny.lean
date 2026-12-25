/-
The tiny branch of the binary64 `atan2_in` (`x > 0`, `|y| ≤ |x|`, `Q = a/b ≤ 2^-55`, `b` normal):
the ends of `arctan Q`, which lies in `[Q - Q/2^109, Q)` (`atan_tiny109`). No binary64 lies in that
interval (`grid_gap`: `a - g·b` would be a nonzero multiple of a lattice step larger than it), so
the ends are the binary64 `lo` just below `Q` and its successor:

    q = RN(a/b) = 0         → [+0, 2^-1074]
    a > q·b                 → [q, q⁺]
    otherwise               → [q⁻, q]

The test `a > q·b` is exact on words: with the significands `A`, `B`, `K` and the biased exponents
(at least `1`) of `a`, `b`, `q` and `s = e_a + 1077 - e_q - e_b`, `4·(a - q·b)` is
`X = A·2^s - 4·K·B` times a power of two, `0 ≤ s` and `|X| ≤ 2B < 2^54` (`RN` is within half an
ulp), so `X` is `A·2^s - 4·K·B` computed modulo `2^64` (`A·2^s` is `0` modulo `2^64` from `s = 64`
up), and `X > 0` is `1 ≤ X ≤ 2^63 - 1` on the word.
-/
module

public import Mathri.Atan2.F64.CR.TinyFn
public import Mathri.F64.Directed
import Mathri.Atan2.F64.CR.TinyRound
import Mathri.Atan2.F64.Word
import Mathri.F64.Abs
import Mathri.F64.Sign
import Mathri.Atan2.F64.CR.Tiny
import Mathri.Atan2.F64.IN.TinyGrid

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

/-! ## The model and the program -/

/-- **The tiny branch of `atan2_in`**: the ends of `arctan(a/b)`. -/
def a2TinyIn (a b : Binary64) : Binary64 × Binary64 :=
  let k := bits64 (a / b) &&& mask63
  if k.toNat < (1#64).toNat then (d64 (0#64).toNat, d64 (1#64).toNat)
  else
    let aw := bits64 a &&& mask63
    let bw := bits64 b &&& mask63
    let s := wExp aw + 1077#64 - wExp k - wExp bw
    let t := if s.toNat < (64#64).toNat then wMan aw <<< (s.toNat % 64) else 0#64
    let D := t - ((wMan k * wMan bw) <<< 2)
    if (D - 1#64).toNat < (0x7fffffffffffffff#64).toNat then (d64 k.toNat, d64 (k + 1#64).toNat)
    else (d64 (k - 1#64).toNat, d64 k.toNat)

/-- `wMan` on words. -/
def wManIR {Γ : List Ty} (w : Exp Γ .u64) : Exp Γ .u64 :=
  .isub w (.shl (.isub (wExpIR w) (.word 1#64)) 52)

/-- The pair `(a, b)`. -/
def a2PairIR {Γ : List Ty} (a b : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .tcons a (.tcons b .tnil)

/-- The tiny branch of `atan2_in`, in the context `[word(b), word(a), b, a, …]`. -/
def a2TinyInIR {Γ : List Ty} : Exp (Tiny64Ctx Γ) (.tup [.f64, .f64]) :=
  -- [k, bw, aw, b, a]
  .note
      (.rem "Tiny ratio Q = a/b <= 2^-55: no double lies in [Q - Q/2^109, Q), where atan(Q) is.") <|
  .let_ "k" (.and (.bits64 (.div64 (v# 3) (v# 2))) (.word mask63))
  (.ite (.ult (v# 0) (.word 1#64))
    (.note (.rem "RN(Q) = 0: atan(Q) lies between 0 and the least subnormal.") <|
      a2PairIR (.ofBits64 (.word 0#64)) (.ofBits64 (.word 1#64)))
    -- [aw', k, bw, aw, …]
    (.note
      (.rem "\nExact test a > q*b on significands, with q = RN(a/b): X = 4*(a - q*b) in units,") <|
    .note (.rem "|X| < 2^54, so it can be computed modulo 2^64.") <|
    .let_ "awp" (.and (v# 2) (.word mask63))
    -- [bw', aw', k, …]
    (.let_ "bwp" (.and (v# 2) (.word mask63))
    -- [s, bw', aw', k, …]
    (.let_ "s" (.isub (.isub (.iadd (wExpIR (v# 1)) (.word 1077#64)) (wExpIR (v# 2))) (wExpIR (v# 0)))
    -- [t, s, bw', aw', k, …]
    (.let_ "t" (.ite (.ult (v# 0) (.word 64#64)) (.shlv (wManIR (v# 2)) (v# 0)) (.word 0#64))
    -- [D, t, s, bw', aw', k, …]
    (.let_ "D" (.isub (v# 0) (.shl (.imul (wManIR (v# 4)) (wManIR (v# 2))) 2))
    (.note (.rem "X > 0: q < Q, so the ends are [q, next(q)]; else [prev(q), q].") <|
    .ite (.ult (.isub (v# 0) (.word 1#64)) (.word 0x7fffffffffffffff#64))
      (a2PairIR (.ofBits64 (v# 5)) (.ofBits64 (.iadd (v# 5) (.word 1#64))))
      (a2PairIR (.ofBits64 (.isub (v# 5) (.word 1#64))) (.ofBits64 (v# 5))))))))))

section
variable (pool : Nat → Binary32)

/-- What a tiny branch of `atan2_in` computes, on any context below. -/
def Tiny64InOK (tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') (.tup [.f64, .f64]))
    (tnF : Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  ∀ {Γ' : List Ty} (a b : Binary64) (ρ : Env Γ'),
    tn.evalP pool (.cons (bits64 b) (.cons (bits64 a) (.cons b (.cons a ρ)))) =
      ((tnF a b).1, (tnF a b).2, ())

theorem a2TinyInIR_ok : Tiny64InOK pool a2TinyInIR a2TinyIn := by
  intro Γ' a b ρ
  simp only [a2TinyInIR, a2PairIR, wManIR, wExpIR, Exp.evalP, Env.get, decide_eq_true_eq]
  unfold a2TinyIn wMan wExp
  dsimp only
  split_ifs <;> rfl

end

/-! ## The branch -/

/-- **The tiny branch of `atan2_in` encloses `arctan(a/b)` strictly.** -/
theorem a2TinyIn_spec {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : 0 < val a)
    (hb : (2 : ℝ) ^ (-1022 : ℤ) ≤ val b) (h54 : val a / val b ≤ 1 / 2 ^ 54) :
    EnclX (a2TinyIn a b).1 (a2TinyIn a b).2 (Real.arctan (val a / val b)) := by
  have hb0 : 0 < val b := lt_of_lt_of_le (two_zpow_pos _) hb
  have hQ0 : 0 < val a / val b := div_pos ha hb0
  obtain ⟨hv1, hv2⟩ := atan_tiny109 hQ0 h54
  have fq : Fin64 (a / b) := div_fin fa fb hb0.ne'
    (by rw [abs_of_pos hQ0]; exact h54.trans (by norm_num))
  have vq := div_val fb fq
  have hq0 : 0 ≤ val (a / b) := by rw [vq]; exact Model.roundAt_nonneg fmt hQ0.le
  obtain ⟨-, -, vqa⟩ := w64_abs fq
  rw [abs_of_nonneg hq0] at vqa
  have wq := mask_toNat (a / b)
  have wqf := w64_fin fq
  set Q := val a / val b with hQd
  set v := Real.arctan Q
  -- no grid point in `[Q - Q/2^109, Q)`
  have gap : ∀ z : Binary64, Fin64 z → val z < Q → val z < Q - Q / 2 ^ 109 := by
    intro z fz hz
    by_contra hc; push Not at hc
    exact tinyIn_grid_gap (onGrid_val fa) (onGrid_val fb) hb0 rfl hQ0 (onGrid_val fz) hc hz
  unfold a2TinyIn
  dsimp only
  generalize hk : bits64 (a / b) &&& mask63 = k at wq
  set kq := ExecFloat.Binary.toNatBits (a / b) % 2 ^ 63 with hkq
  have hkn : k.toNat = kq := wq
  by_cases h0 : k.toNat < (1#64).toNat
  · -- `RN(Q) = 0`: `Q ≤ 2^-1075`
    rw [ite_eq_left h0]
    simp only [BitVec.toNat_ofNat] at h0 ⊢
    have hk0 : kq = 0 := by omega
    obtain ⟨-, z0⟩ := tinyIn_dec_val (w := 0) (by norm_num)
    obtain ⟨f1, z1⟩ := tinyIn_dec_val (w := 1) (by norm_num)
    have e0 : val (d64 0) = 0 := by rw [z0]; simp [wM]
    have e1 : val (d64 1) = 2 ^ (-1074 : ℤ) := by rw [z1]; simp [wM, wE]
    have hr0 : Model.roundAt fmt Q = 0 := by rw [← vq, ← vqa, hk0, e0]
    have hgr := round_nearest (onGrid_val f1) Q
    rw [hr0, e1, zero_sub, abs_neg, abs_of_pos hQ0] at hgr
    have hq109 : Q / 2 ^ 109 < Q := div_lt_self hQ0 (by norm_num)
    refine encl_adj (w := 0) (by norm_num) ?_ ?_
    · rw [e0]; linarith only [hv2, hq109]
    rw [show (0 + 1 : ℕ) = 1 from rfl, e1]
    have hp := two_zpow_pos (-1074)
    clear_value Q v
    generalize (2 : ℝ) ^ (-1074 : ℤ) = T at hgr hp ⊢
    have hQ1 : 2 * Q ≤ T := by
      rcases le_or_gt Q T with hl | hl
      · rw [abs_of_nonneg (by linarith only [hl])] at hgr; linarith only [hgr]
      · rw [abs_of_neg (by linarith only [hl])] at hgr; linarith only [hgr, hQ0, hp]
    linarith only [hv1, hQ1, hQ0]
  -- `q ≥ 2^-1074`: the words around it, and `RN`
  rw [ite_eq_right h0]
  have hk1 : 1 ≤ kq := by simp only [BitVec.toNat_ofNat] at h0; omega
  have hkq : kq < 2 ^ 62 := by
    by_contra hc; push Not at hc
    have h2 : val (d64 (2 ^ 62)) ≤ val (d64 kq) := by
      rcases hc.lt_or_eq with h | h
      · exact (w64_lt h wqf).le
      · rw [h]
    have e2 : val (d64 (2 ^ 62)) = 2 := by
      rw [(tinyIn_dec_val (w := 2 ^ 62) (by norm_num)).2]; simp [wM, wE]; norm_num
    rw [vqa, vq, e2] at h2
    have hr := round_nearest (g := 0) (by simpa using onGrid_of_int 0 0 (by norm_num) (by norm_num)) Q
    rw [zero_sub, abs_neg, abs_of_pos hQ0] at hr
    have := (abs_le.1 hr).2
    linarith only [this, h2, h54]
  have hsucc := tinyIn_succ_val (w := kq) (by omega)
  have hpred := tinyIn_succ_val (w := kq - 1) (by omega)
  rw [Nat.sub_add_cancel hk1] at hpred
  rw [vqa, vq] at hsucc hpred
  set q := Model.roundAt fmt Q with hqd
  set u : ℝ := 2 ^ ((wE kq : ℤ) - 1075) with hud
  set u' : ℝ := 2 ^ ((wE (kq - 1) : ℤ) - 1075) with hu'd
  have hu0 : 0 < u' := two_zpow_pos _
  have huu : u' ≤ u := zpow_le_zpow_right₀ (by norm_num) (by unfold wE; omega)
  set p := val (d64 (kq - 1)) with hpd
  have fp : Fin64 (d64 (kq - 1)) := (tinyIn_dec_val (w := kq - 1) (by omega)).1
  have fs : Fin64 (d64 (kq + 1)) := (tinyIn_dec_val (w := kq + 1) (by omega)).1
  have hR1 := round_nearest (onGrid_val fs) Q
  have hR2 := round_nearest (onGrid_val fp) Q
  rw [← hqd, hsucc] at hR1
  rw [← hqd, ← hpd] at hR2
  have hu1 : 0 < u := two_zpow_pos _
  have hpQ : p < Q := by
    by_contra h; push Not at h
    rw [abs_of_nonneg (by linarith only [h, hpred, hu0]), abs_of_nonneg (by linarith only [h])]
      at hR2
    linarith only [hR2, hpred, hu0]
  have hQs : Q < q + u := by
    by_contra h; push Not at h
    rw [abs_of_nonpos (by linarith only [h, hu1]), abs_of_nonpos (by linarith only [h])] at hR1
    linarith only [hR1, hu1]
  have hhalf : |Q - q| ≤ u / 2 := by
    rcases le_or_gt Q q with hc | hc
    · rw [abs_of_nonneg (by linarith only [hc]), abs_of_neg (by linarith only [hpQ])] at hR2
      rw [abs_of_nonpos (by linarith only [hc])]
      linarith only [hR2, hpred, huu]
    · rw [abs_of_neg (by linarith only [hc]), abs_of_pos (by linarith only [hQs])] at hR1
      rw [abs_of_pos (by linarith only [hc])]
      linarith only [hR1]
  -- the test is `q·b < a`
  have haw := mask_toNat a
  have hbw := mask_toNat b
  obtain ⟨-, -, va⟩ := w64_abs fa
  obtain ⟨-, -, vb⟩ := w64_abs fb
  rw [abs_of_pos ha] at va
  rw [abs_of_pos hb0] at vb
  have wa := w64_fin fa
  have wb := w64_fin fb
  set aw := ExecFloat.Binary.toNatBits a % 2 ^ 63
  set bw := ExecFloat.Binary.toNatBits b % 2 ^ 63
  rw [(tinyIn_dec_val wa).2] at va
  rw [(tinyIn_dec_val wb).2] at vb
  have hbn : 2 ^ 52 ≤ bw := by
    by_contra hc; push Not at hc
    have e1 : wE bw = 1 := by unfold wE; omega
    have e2 : wM bw = bw := by unfold wM wE; omega
    rw [e1, e2] at vb
    have h3 : (bw : ℝ) < 2 ^ 52 := by exact_mod_cast hc
    have h4 : val b < 2 ^ (-1022 : ℤ) := by
      rw [← vb, show ((1 : ℕ) : ℤ) - 1075 = -1074 by norm_num,
        show (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ 52 * 2 ^ (-1074 : ℤ) by
          rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; norm_num]
      exact mul_lt_mul_of_pos_right h3 (two_zpow_pos _)
    linarith only [h4, hb]
  have hT := tinyIn_test_iff (A := wM aw) (B := wM bw) (K := wM kq) (ea := wE aw) (eb := wE bw)
    (ek := wE kq) (wM_lt aw (by omega)) (by unfold wM wE; omega) (wM_lt bw (by omega))
    (by unfold wM wE; omega) (wM_lt kq (by omega)) (by unfold wE; omega) (by unfold wE; omega)
    (by unfold wE; omega) (by unfold wE; omega) (by unfold wE; omega) (by
      rw [va, vb, ← (tinyIn_dec_val (w := kq) (by omega)).2, vqa, vq]; exact hhalf)
  have ewe : ∀ w : ℕ, w < 2 ^ 63 → ∀ x : BitVec 64, x.toNat = w →
      wExp x = BitVec.ofNat 64 (wE w) := by
    intro w hw x hx
    apply BitVec.eq_of_toNat_eq
    rw [wExp_toNat, hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold wE; omega)]
  have ewm : ∀ w : ℕ, w < 2 ^ 63 → ∀ x : BitVec 64, x.toNat = w →
      wMan x = BitVec.ofNat 64 (wM w) := by
    intro w hw x hx
    apply BitVec.eq_of_toNat_eq
    rw [wMan_toNat (by omega), hx, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_trans (wM_lt w hw) (by norm_num))]
  rw [ewe aw (by omega) _ haw, ewe kq (by omega) _ hkn, ewe bw (by omega) _ hbw,
    ewm aw (by omega) _ haw, ewm kq (by omega) _ hkn, ewm bw (by omega) _ hbw] at *
  have hqv : val (d64 kq) = q := by rw [vqa, vq]
  have hk1' : (k + 1#64).toNat = kq + 1 := by
    rw [BitVec.toNat_add, hkn]; simp only [BitVec.toNat_ofNat]; omega
  have hkm : (k - 1#64).toNat = kq - 1 := by
    rw [BitVec.toNat_sub, hkn]; simp only [BitVec.toNat_ofNat]; omega
  dsimp only at hT
  by_cases hR : (wM kq : ℝ) * 2 ^ ((wE kq : ℤ) - 1075) * ((wM bw : ℝ) * 2 ^ ((wE bw : ℤ) - 1075)) <
      (wM aw : ℝ) * 2 ^ ((wE aw : ℤ) - 1075)
  · -- `q < Q`: `[q, q⁺]`
    rw [ite_eq_left (hT.2 hR)]
    have hqQ : q < Q := by
      have := hR
      rw [← (tinyIn_dec_val (w := kq) (by omega)).2, hqv, va, vb] at this
      rw [hQd, lt_div_iff₀ hb0]; exact this
    dsimp only
    rw [hkn, hk1']
    refine encl_adj (by omega) ?_ ?_
    · rw [hqv]
      have := gap (d64 kq) ((tinyIn_dec_val (w := kq) (by omega)).1) (by rw [hqv]; exact hqQ)
      rw [hqv] at this
      linarith only [this, hv2]
    · rw [hsucc]; linarith only [hv1, hQs]
  · -- `Q ≤ q`: `[q⁻, q]`
    rw [ite_eq_right (fun h => hR (hT.1 h))]
    have hQq : Q ≤ q := by
      by_contra hc; push Not at hc
      apply hR
      rw [← (tinyIn_dec_val (w := kq) (by omega)).2, hqv, va, vb]
      rw [hQd, lt_div_iff₀ hb0] at hc; exact hc
    dsimp only
    rw [hkn, hkm]
    have e : kq - 1 + 1 = kq := Nat.sub_add_cancel hk1
    have h := encl_adj (w := kq - 1) (v := v) (by omega) ?_ ?_
    · rwa [e] at h
    · have := gap (d64 (kq - 1)) fp hpQ
      linarith only [this, hv2]
    · rw [e, hqv]; linarith only [hv1, hQq]

end Mathri.Atan2
