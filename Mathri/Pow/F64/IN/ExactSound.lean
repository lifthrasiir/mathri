/-
**The exact check of `pow_in` is sound** (`pxv_sound`): where `pxvOK` passes, `x^y` is the binary64
`z` the accurate path named.
-/
module

public import Mathri.Pow.F64.IN.Exact
public import Mathri.Pow.F64.Fn
import Mathri.Pow.F64.CR.ExactSound
import Mathri.F64.Word
import Mathri.IR.LinWord

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats
open Mathri.IR.Lin (bv_shr)

set_option exponentiation.threshold 2000

/-- A finite word below `2^63` is its stripped significand times its power of two. -/
private theorem pxv_val {w : BitVec 64} (hw : w.toNat < 2 ^ 63) (hz : Fin64 (ofW64 w)) :
    val (ofW64 w) = ((pxXS w).1.toNat : ℝ) * (2 : ℝ) ^ (((pxXS w).2.toNat : ℤ) - 1075) := by
  have hb : ExecFloat.Binary.toNatBits (ofW64 w) = w.toNat := toNatBits_ofW64 w
  obtain ⟨hv, h0⟩ := px_word (ofW64 w) hz
  rw [hb] at hv h0
  rw [abs_of_nonneg (h0 hw), ← px_real (pxXS_spec hw).1] at hv
  exact hv

set_option maxRecDepth 100000 in
/-- **The case `mx = 1`**: `(ex - 1075)·y` is `ez - 1075`. -/
private theorem pxv_caseA {sy ey my ex mz ez : BitVec 64} {yv : ℝ}
    (hex : ex.toNat ≤ 2110) (hez : ez.toNat ≤ 2110) (hsy : sy.toNat ≤ 1)
    (hyv : |yv| = (my.toNat : ℝ) * (2 : ℝ) ^ ((ey.toNat : ℤ) - 1075))
    (hyp : sy.toNat = 0 → 0 ≤ yv) (hyn : sy.toNat = 1 → yv ≤ 0)
    (hok : pxvOKA sy ey my ex mz ez = true) :
    mz = 1#64 ∧ ((ex.toNat : ℝ) - 1075) * yv = (ez.toNat : ℝ) - 1075 := by
  unfold pxvOKA at hok
  rw [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq] at hok
  obtain ⟨h1, h⟩ := hok
  refine ⟨h1, ?_⟩
  rcases h with ⟨hx1, hz1⟩ | h
  · rw [hx1, hz1]; simp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h3, h4, h5⟩ := h
  -- `|y| = N·2^-k`
  have hshape : (pxvK ey).toNat ≤ 10 ∧ (pxvN ey my).toNat < 2048 * 2 ^ 10 ∧
      |yv| = ((pxvN ey my).toNat : ℝ) * (2 : ℝ) ^ (-((pxvK ey).toNat : ℤ)) := by
    unfold pxvK pxvN
    by_cases hfr : ey.toNat < 1075
    · simp only [hfr, decide_true, ite_true, decide_eq_true_eq] at h2 ⊢
      have hk : (1075#64 - ey).toNat = 1075 - ey.toNat := bv_rsub_small (by norm_num) hfr.le
      rw [hk] at h2 ⊢
      refine ⟨by omega, by omega, ?_⟩
      rw [hyv]; congr 2; push_cast [Nat.cast_sub hfr.le]; ring
    · simp only [hfr, decide_false, Bool.false_eq_true, ite_false, decide_eq_true_eq] at h2 ⊢
      have hsh : (ey - 1075#64).toNat = ey.toNat - 1075 := bv_sub_small (by norm_num) (by omega)
      rw [hsh] at h2 ⊢
      have hlt : my.toNat * 2 ^ (ey.toNat - 1075) < 2048 * 2 ^ 10 :=
        Nat.mul_lt_mul_of_lt_of_le h3 (Nat.pow_le_pow_right (by norm_num) (by omega))
          (by positivity)
      have hn : (my <<< ((ey.toNat - 1075) % 64)).toNat = my.toNat * 2 ^ (ey.toNat - 1075) := by
        rw [Nat.mod_eq_of_lt (by omega : ey.toNat - 1075 < 64)]
        exact bv_shl_small (lt_of_lt_of_le hlt (by norm_num))
      rw [hn]
      refine ⟨by simp, hlt, ?_⟩
      rw [hyv, show ((ey.toNat : ℤ) - 1075) = ((ey.toNat - 1075 : ℕ) : ℤ)
        by omega, zpow_natCast]
      simp
  obtain ⟨hk10, hN, hyk⟩ := hshape
  have hk64 : (pxvK ey).toNat % 64 = (pxvK ey).toNat := Nat.mod_eq_of_lt (by omega)
  unfold pxvP at h5
  rw [hk64] at h4 h5
  generalize hkd : (pxvK ey).toNat = k at *
  generalize pxvN ey my = N at *
  -- `d = |ex - 1075| = q·2^k`
  have hd : (pxD ex).toNat ≤ 2110 := by
    unfold pxD; split_ifs with h
    · rw [bv_rsub_small (by norm_num) (by simp only [decide_eq_true_eq] at h; exact h.le)]; omega
    · rw [bv_sub_small (by norm_num) (by simp at h; omega)]; omega
  have hq : (pxD ex >>> k).toNat = (pxD ex).toNat / 2 ^ k := bv_shr _ k
  have hqd : (pxD ex).toNat / 2 ^ k ≤ 2110 := (Nat.div_le_self _ _).trans hd
  have hqk : (pxD ex).toNat / 2 ^ k * 2 ^ k = (pxD ex).toNat := by
    have := congrArg BitVec.toNat h4
    rwa [bv_shl_small (by rw [hq]; exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)),
      hq] at this
  have hpb : (pxD ex).toNat / 2 ^ k * N.toNat ≤ 2110 * (2048 * 2 ^ 10) := Nat.mul_le_mul hqd hN.le
  have hp : (pxD ex >>> k * N).toNat = (pxD ex).toNat / 2 ^ k * N.toNat := by
    rw [bv_mul_small, hq]
    rw [hq]; exact lt_of_le_of_lt hpb (by norm_num)
  have hreal : ((pxD ex).toNat : ℝ) * |yv| = ((pxD ex >>> k * N).toNat : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) hqk
    push_cast at h
    rw [hyk, hp, ← h, zpow_neg, zpow_natCast, Nat.cast_mul]
    field_simp
  have hpb' : (pxD ex >>> k * N).toNat ≤ 2110 * (2048 * 2 ^ 10) := hp ▸ hpb
  generalize pxD ex >>> k * N = p at *
  -- the sign of `y` against that of `ex - 1075`
  have hsy01 : sy = 0#64 ∨ sy = 1#64 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hsy with h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; exact BitVec.eq_of_toNat_eq h
  have hsum : (ez + p).toNat = ez.toNat + p.toNat := bv_add_small (by omega)
  have hsum' : (1075#64 + p).toNat = 1075 + p.toNat := bv_add_small (by
    rw [show (1075#64 : BitVec 64).toNat = 1075 from rfl]; omega)
  by_cases hlt : ex.toNat < 1075
  · have hdv : ((pxD ex).toNat : ℝ) = 1075 - ex.toNat := by
      unfold pxD; rw [ite_eq_left (by simpa using hlt), bv_rsub_small (by norm_num) hlt.le]
      push_cast [Nat.cast_sub hlt.le]; ring
    simp only [hlt, ite_true] at h5
    rcases hsy01 with hs | hs
    · rw [hs, ite_eq_left (by decide)] at h5
      have h6 := congrArg (fun w : BitVec 64 => (w.toNat : ℝ)) (of_decide_eq_true h5)
      simp only [hsum, show (1075#64 : BitVec 64).toNat = 1075 from rfl] at h6
      push_cast at h6
      rw [abs_of_nonneg (hyp (by rw [hs]; rfl)), hdv] at hreal
      linarith only [hreal, h6]
    · rw [hs, ite_eq_right (by decide)] at h5
      have h6 := congrArg (fun w : BitVec 64 => (w.toNat : ℝ)) (of_decide_eq_true h5)
      simp only [hsum'] at h6
      push_cast at h6
      rw [abs_of_nonpos (hyn (by rw [hs]; rfl)), hdv] at hreal
      linarith only [hreal, h6]
  · have hdv : ((pxD ex).toNat : ℝ) = ex.toNat - 1075 := by
      unfold pxD; rw [ite_eq_right (by simpa using hlt), bv_sub_small (by norm_num) (by omega)]
      push_cast [Nat.cast_sub (not_lt.1 hlt)]; ring
    simp only [hlt, ite_false] at h5
    rcases hsy01 with hs | hs
    · rw [hs, ite_eq_right (by decide)] at h5
      have h6 := congrArg (fun w : BitVec 64 => (w.toNat : ℝ)) (of_decide_eq_true h5)
      simp only [hsum'] at h6
      push_cast at h6
      rw [abs_of_nonneg (hyp (by rw [hs]; rfl)), hdv] at hreal
      linarith only [hreal, h6]
    · rw [hs, ite_eq_left (by decide)] at h5
      have h6 := congrArg (fun w : BitVec 64 => (w.toNat : ℝ)) (of_decide_eq_true h5)
      simp only [hsum, show (1075#64 : BitVec 64).toNat = 1075 from rfl] at h6
      push_cast at h6
      rw [abs_of_nonpos (hyn (by rw [hs]; rfl)), hdv] at hreal
      linarith only [hreal, h6]

/-- **The general case on naturals**: `x^y = r^n·2^(A-B-1075)` from the checked quantities. -/
private theorem pxv_pow_nat {x y : ℝ} {mx ex my ey kk n r5 t q c A B : ℕ}
    (hx : x = (mx : ℝ) * (2 : ℝ) ^ ((ex : ℤ) - 1075))
    (hy : y = (my : ℝ) * (2 : ℝ) ^ ((ey : ℤ) - 1075))
    (hshape : (ey < 1075 ∧ kk = 1075 - ey ∧ kk < 6 ∧ n = my) ∨
      (1075 ≤ ey ∧ kk = 0 ∧ n = my * 2 ^ (ey - 1075)))
    (hroot : r5 ^ 2 ^ kk = mx) (ht : t = ex + 13) (htk : t % 2 ^ kk = 0) (hq : q = t / 2 ^ kk)
    (hc : c = 1088 / 2 ^ kk) (hA : A = q * n + 1075) (hB : B = c * n) (hBA : B ≤ A) :
    x ^ y = ((r5 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ (((A - B : ℕ) : ℤ) - 1075) := by
  have hk5 : kk ≤ 5 := by rcases hshape with h | h <;> omega
  have hy' : y = (n : ℝ) / 2 ^ kk := by
    rw [hy]
    rcases hshape with ⟨h1, h2, -, h4⟩ | ⟨h1, h2, h4⟩
    · rw [h4, h2, show ((ey : ℤ) - 1075) = -((1075 - ey : ℕ) : ℤ) by push_cast [h1.le]; ring,
        zpow_neg, zpow_natCast, div_eq_mul_inv]
    · rw [h4, h2, show ((ey : ℤ) - 1075) = ((ey - 1075 : ℕ) : ℤ) by push_cast [h1]; ring,
        zpow_natCast]
      push_cast; ring
  have hck : 1088 = 2 ^ kk * c := by
    rw [hc]; interval_cases kk <;> norm_num
  have htq : t = 2 ^ kk * q := by
    rw [hq]; exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero htk)).symm
  set d : ℤ := (q : ℤ) - c with hd
  have hed : (ex : ℤ) - 1075 = 2 ^ kk * d := by
    have : (ex : ℤ) + 13 = 2 ^ kk * q := by exact_mod_cast (ht ▸ htq)
    have h2 : (1088 : ℤ) = 2 ^ kk * c := by exact_mod_cast hck
    rw [hd]; linarith only [this, h2]
  have hx' : x = ((r5 : ℝ) * 2 ^ d) ^ (2 ^ kk : ℕ) := by
    rw [hx, hed, show (2 : ℤ) ^ kk * d = d * ((2 ^ kk : ℕ) : ℤ) by push_cast; ring, zpow_mul,
      zpow_natCast, mul_pow, ← hroot]
    push_cast; ring
  have heb : ((A - B : ℕ) : ℤ) - 1075 = d * n := by
    rw [hd, Nat.cast_sub hBA, hA, hB]; push_cast; ring
  rw [hx', hy', px_rpow (by positivity), mul_pow, heb, zpow_mul, zpow_natCast]
  push_cast; ring

/-- **The general case**: `x^y = m·2^(A-B-1075)`. -/
private theorem pxv_caseB {sy ey my ex mx : BitVec 64} {xv yv : ℝ} {fin : Bool}
    (hxv : xv = (mx.toNat : ℝ) * (2 : ℝ) ^ ((ex.toNat : ℤ) - 1075))
    (hyv : |yv| = (my.toNat : ℝ) * (2 : ℝ) ^ ((ey.toNat : ℤ) - 1075))
    (hys : sy.toNat = 0 → 0 ≤ yv) (hpos : 0 < xv) (hex : ex.toNat ≤ 2110)
    (hok : pxOKBW sy ey my (pxQ mx ex my ey) mx fin = true) :
    fin = true ∧
      xv ^ yv = ((pxQ mx ex my ey).m.toNat : ℝ) *
        (2 : ℝ) ^ ((((pxQ mx ex my ey).A - (pxQ mx ex my ey).B).toNat : ℤ) - 1075) := by
  set Q := pxQ mx ex my ey with hQ
  have qn : Q.n = if decide (ey.toNat < 1075) then my else my <<< ((ey - 1075#64).toNat % 64) := rfl
  have qk : Q.kk = if decide (ey.toNat < 1075) then 1075#64 - ey else 0#64 := rfl
  have qt : Q.t = ex + 13#64 := rfl
  have qm : Q.m = pxMulW Q.n Q.r5 pxJs Q.r5 := rfl
  have qA : Q.A = (Q.t >>> (Q.kk.toNat % 64)) * Q.n + 1075#64 := rfl
  have qB : Q.B = (1088#64 >>> (Q.kk.toNat % 64)) * Q.n := rfl
  unfold pxOKBW at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hok
  obtain ⟨hs, hyc, r0, r1, r2, r3, r4, hlow, hRT, hAB, hfin⟩ := hok
  refine ⟨hfin, ?_⟩
  have hyp : 0 ≤ yv := hys (by rw [hs]; rfl)
  rw [abs_of_nonneg hyp] at hyv
  -- the shape of `y`: `n`, `kk`
  have hshape : ((ey.toNat < 1075 ∧ Q.kk.toNat = 1075 - ey.toNat ∧ Q.kk.toNat < 6 ∧
      Q.n.toNat = my.toNat) ∨
      (1075 ≤ ey.toNat ∧ Q.kk.toNat = 0 ∧ Q.n.toNat = my.toNat * 2 ^ (ey.toNat - 1075))) ∧
      Q.n.toNat < 35 := by
    by_cases hfr : ey.toNat < 1075
    · simp only [hfr, ite_true, Bool.and_eq_true, decide_eq_true_eq, decide_true] at hyc qn qk
      have hk' : (1075#64 - ey).toNat = 1075 - ey.toNat := bv_rsub_small (by norm_num) hfr.le
      have hk : Q.kk.toNat = 1075 - ey.toNat := by rw [qk]; exact hk'
      rw [hk'] at hyc
      rw [hk]
      refine ⟨Or.inl ⟨hfr, rfl, hyc.1, by rw [qn]⟩, by rw [qn]; exact hyc.2⟩
    · simp only [hfr, ite_false, Bool.and_eq_true, decide_eq_true_eq, decide_false,
        Bool.false_eq_true] at hyc qn qk
      have hsh : (ey - 1075#64).toNat = ey.toNat - 1075 := bv_sub_small (by norm_num) (by omega)
      rw [hsh] at hyc qn
      have hn : Q.n.toNat = my.toNat * 2 ^ (ey.toNat - 1075) := by
        rw [qn, Nat.mod_eq_of_lt (by omega : ey.toNat - 1075 < 64)]
        refine bv_shl_small (lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hyc.2.1
          (Nat.pow_le_pow_right (by norm_num) (show ey.toNat - 1075 ≤ 5 by omega))
            (by positivity))
          (by norm_num))
      refine ⟨Or.inr ⟨not_lt.1 hfr, by rw [qk]; rfl, hn⟩, hyc.2.2⟩
  obtain ⟨hsh, hn35⟩ := hshape
  have hk5 : Q.kk.toNat ≤ 5 := by rcases hsh with h | h <;> omega
  have hkm : Q.kk.toNat % 64 = Q.kk.toNat := Nat.mod_eq_of_lt (by omega)
  have hroot : Q.r5.toNat ^ 2 ^ Q.kk.toNat = mx.toNat := pxRoots hk5 r0 r1 r2 r3 r4
  have ht : Q.t.toNat = ex.toNat + 13 := by rw [qt]; exact bv_add_small (by simp; omega)
  rw [hkm] at hlow qA qB
  have htk : Q.t.toNat % 2 ^ Q.kk.toNat = 0 := by
    rw [← bv_low Q.t (by omega), hlow]; rfl
  have hq : (Q.t >>> Q.kk.toNat).toNat = Q.t.toNat / 2 ^ Q.kk.toNat := bv_shr _ _
  have hc : (1088#64 >>> Q.kk.toNat).toNat = 1088 / 2 ^ Q.kk.toNat := bv_shr _ _
  have hqn : Q.t.toNat / 2 ^ Q.kk.toNat * Q.n.toNat ≤ (2110 + 13) * 35 :=
    Nat.mul_le_mul ((Nat.div_le_self _ _).trans (by omega)) hn35.le
  have hAv : Q.A.toNat = Q.t.toNat / 2 ^ Q.kk.toNat * Q.n.toNat + 1075 := by
    have h1 : ((Q.t >>> Q.kk.toNat) * Q.n).toNat = Q.t.toNat / 2 ^ Q.kk.toNat * Q.n.toNat := by
      rw [bv_mul_small, hq]; rw [hq]; omega
    rw [qA, bv_add_small, h1]
    · rfl
    · rw [h1, show (1075#64 : BitVec 64).toNat = 1075 from rfl]; omega
  have hBv : Q.B.toNat = 1088 / 2 ^ Q.kk.toNat * Q.n.toNat := by
    rw [qB, bv_mul_small, hc]
    rw [hc]; exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.div_le_self _ _) hn35.le) (by norm_num)
  have hBA : Q.B.toNat ≤ Q.A.toNat := not_lt.1 hAB
  have hAB' : (Q.A - Q.B).toNat = Q.A.toNat - Q.B.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.2 hBA)
  have hidx : (Q.n.setWidth 32).toNat % 64 = Q.n.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hidx] at hRT
  -- `n ≠ 0`, as `x ≠ 0`
  have hn1 : 1 ≤ Q.n.toNat := by
    by_contra h0
    have h0' : Q.n.toNat = 0 := by omega
    have hr0 : Q.r5.toNat = 0 := by
      have := not_lt.1 hRT; rw [h0'] at this
      have e : (pxRT.getD 0 0).toNat = 0 := rfl
      omega
    rw [hr0, zero_pow (by positivity)] at hroot
    rw [hxv, ← hroot] at hpos
    simp at hpos
  have hr54 : Q.r5.toNat ^ Q.n.toNat < 2 ^ 54 :=
    lt_of_le_of_lt (Nat.pow_le_pow_left (not_lt.1 hRT) _) (pxRT_spec hn1 (by omega)).1
  have hm : Q.m.toNat = Q.r5.toNat ^ Q.n.toNat := by rw [qm]; exact pxMulW_spec hn1 (by omega) hr54
  rw [hm, hAB']
  exact pxv_pow_nat hxv hyv hsh hroot ht htk rfl rfl hAv hBv hBA

set_option maxRecDepth 100000 in
/-- **Where the test passes, `x^y = z`.** -/
theorem pxv_sound {ax : BitVec 64} {y : Binary64} {aw : BitVec 64} (hx : Fin64 (ofW64 ax))
    (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y) (hz : Fin64 (ofW64 (pxvL aw)))
    (hok : pxvOK ax y aw = true) :
    val (ofW64 ax) ^ val y = val (ofW64 (pxvL aw)) := by
  have hxw : ExecFloat.Binary.toNatBits (ofW64 ax) = ax.toNat := toNatBits_ofW64 ax
  have hax63 : ax.toNat < 2 ^ 63 := by
    have := (val_word_sign (ofW64 ax) hx).2.1
    rw [hxw] at this
    by_contra h; push Not at h; linarith only [this h, hpos]
  have hL : (pxvL aw).toNat < 2 ^ 63 := by
    unfold pxvL
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by positivity)
  set wy := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) with hwyd
  have hwy : wy.toNat = ExecFloat.Binary.toNatBits y := Mathri.F64.word64_toNat y
  have hxv := pxv_val hax63 hx
  have hzv := pxv_val hL hz
  obtain ⟨hyv, hys⟩ := px_word y fy
  rw [← hwy] at hyv hys
  obtain ⟨-, X2, -⟩ := pxXS_spec hax63
  obtain ⟨-, Z2, -⟩ := pxXS_spec hL
  obtain ⟨Y1, -, -⟩ := pxYS_spec wy
  rw [← px_real Y1] at hyv
  have hsy : (wy >>> 63).toNat = wy.toNat / 2 ^ 63 := bv_shr wy 63
  have hwlt : wy.toNat < 2 ^ 64 := wy.isLt
  have hsy1 : (wy >>> 63).toNat ≤ 1 := by omega
  have hyp : (wy >>> 63).toNat = 0 → 0 ≤ val y := fun h => hys (by omega)
  have hyn : (wy >>> 63).toNat = 1 → val y ≤ 0 := fun h =>
    (val_word_sign y fy).2.1 (by omega)
  dsimp only [pxvOK] at hok
  rw [← hwyd] at hok
  generalize wy >>> 63 = sy at *
  generalize pxXS ax = X at *
  generalize pxYS wy = Y at *
  generalize pxXS (pxvL aw) = Z at *
  obtain ⟨mx, ex⟩ := X
  obtain ⟨my, ey⟩ := Y
  obtain ⟨mz, ez⟩ := Z
  simp only at hok X2 Z2 hxv hyv hzv
  rw [hzv]
  generalize val (ofW64 ax) = xv at *
  generalize val y = yv at *
  by_cases hA : mx = 1#64
  · simp only [hA, decide_true, ite_true] at hok
    obtain ⟨h1, h2⟩ := pxv_caseA (by omega) (by omega) hsy1 hyv hyp hyn hok
    rw [hA] at hxv
    simp only [show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.cast_one, one_mul] at hxv
    rw [h1, hxv, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.cast_one, one_mul,
      ← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
    push_cast
    rw [h2]
  · simp only [hA, decide_false, Bool.false_eq_true, ite_false] at hok
    obtain ⟨hfin, hpow⟩ := pxv_caseB hxv hyv hyp hpos (by omega) hok
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hfin
    rw [hpow, hfin.1, hfin.2]

end Mathri.Pow
