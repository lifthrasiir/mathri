/-
**The exact path of the correctly rounded binary64 `pow` is sound**, with no axiom (`px_sound`):
where its test `pxOK` passes on the magnitude word `ax` of a finite `x > 0` and a finite `y`, its
word `pxWd` holds `RN64(x^y)`. The words' quantities as naturals, then `px_caseA` or
`px_caseB_nat`.
-/
module

public import Mathri.Pow.F64.CR.ExactSpec
public import Mathri.Pow.F64.P0.Spec
import Mathri.IR.LinWord
public import Mathri.F64.Word

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (bv_shr)

set_option exponentiation.threshold 2000

/-- `r^n` with no step taken, for `n = 0`. -/
private theorem pxMulW_zero {n r : BitVec 64} (hn : n.toNat = 0) :
    ∀ (js : List ℕ) (m : BitVec 64), pxMulW n r js m = m
  | [], m => rfl
  | j :: js, m => by
    unfold pxMulW pxMStep
    rw [ite_eq_right (by simp only [decide_eq_true_eq]; omega)]
    exact pxMulW_zero hn js m

theorem bv_sub_small {a : BitVec 64} {b : ℕ} (hb : b < 2 ^ 64) (h : b ≤ a.toNat) :
    (a - BitVec.ofNat 64 b).toNat = a.toNat - b := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; exact h),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]

theorem bv_rsub_small {a : BitVec 64} {b : ℕ} (hb : b < 2 ^ 64) (h : a.toNat ≤ b) :
    (BitVec.ofNat 64 b - a).toNat = b - a.toNat := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]; exact h),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]

theorem bv_mul_small {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

theorem bv_add_small {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem bv_shl_small {a : BitVec 64} {s : ℕ} (h : a.toNat * 2 ^ s < 2 ^ 64) :
    (a <<< s).toNat = a.toNat * 2 ^ s := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

theorem bv_low (t : BitVec 64) {k : ℕ} (hk : k < 64) :
    (t &&& ((1#64 <<< k) - 1#64)).toNat = t.toNat % 2 ^ k := by
  have h1 : (1#64 <<< k).toNat = 2 ^ k := by
    rw [bv_shl_small (by simp; exact Nat.pow_lt_pow_right (by norm_num) hk)]; simp
  have h2 : ((1#64 <<< k) - 1#64).toNat = 2 ^ k - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1]; exact Nat.one_le_two_pow), h1]; rfl
  rw [BitVec.toNat_and, h2, Nat.and_two_pow_sub_one_eq_mod]

set_option maxRecDepth 100000 in
/-- **The exact path is sound**: where `pxOK` passes, `pxWd` holds `RN64(x^y)`. -/
theorem px_sound {ax : BitVec 64} {y : Binary64} (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax))
    (fy : Fin64 y) (hok : pxOK ax y = true) :
    RN64 (ofW64 (pxWd ax y)) (val (ofW64 ax) ^ val y) := by
  have hxw : ExecFloat.Binary.toNatBits (ofW64 ax) = ax.toNat := toNatBits_ofW64 ax
  have hax63 : ax.toNat < 2 ^ 63 := by
    have := (val_word_sign (ofW64 ax) hx).2.1
    rw [hxw] at this
    by_contra h; push Not at h; linarith only [this h, hpos]
  set wy := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) with hwyd
  have hwy : wy.toNat = ExecFloat.Binary.toNatBits y := Mathri.F64.word64_toNat y
  obtain ⟨hxv, -⟩ := px_word (ofW64 ax) hx
  rw [hxw, abs_of_pos hpos] at hxv
  obtain ⟨hyv, hys⟩ := px_word y fy
  rw [← hwy] at hyv hys
  obtain ⟨X1, X2, X3⟩ := pxXS_spec hax63
  obtain ⟨Y1, Y2, Y3⟩ := pxYS_spec wy
  rw [← px_real X1] at hxv
  rw [← px_real Y1] at hyv
  have hyneg : 2 ^ 63 ≤ wy.toNat → val y ≤ 0 := by
    rw [hwy]; exact (val_word_sign y fy).2.1
  have hsy : (wy >>> 63).toNat = wy.toNat / 2 ^ 63 := bv_shr wy 63
  have hwlt : wy.toNat < 2 ^ 64 := wy.isLt
  dsimp only [pxOK] at hok
  dsimp only [pxWd]
  rw [← hwyd] at hok ⊢
  generalize pxXS ax = X at *
  generalize pxYS wy = Y at *
  obtain ⟨mx, ex⟩ := X
  obtain ⟨my, ey⟩ := Y
  simp only at hok X1 X2 X3 Y1 Y2 Y3 hxv hyv ⊢
  generalize val (ofW64 ax) = xv at *
  generalize val y = yv at *
  by_cases hA : mx = 1#64
  · -- `x = 2^(ex-1075)`
    simp only [hA, decide_true, ite_true] at hok ⊢
    unfold pxOKA at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hok
    rw [hA] at hxv
    simp only [show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.cast_one, one_mul] at hxv
    have hex : ex.toNat ≤ 2110 := X2
    -- `k = 1075 - ey`, `y = ±my·2^-k`
    have hk : (1075#64 - ey).toNat = 1075 - ey.toNat := bv_rsub_small (by norm_num) (by omega)
    rw [hk] at h2 h5 h6
    set k := 1075 - ey.toNat with hkd
    have hk64 : k % 64 = k := Nat.mod_eq_of_lt (by omega)
    rw [hk64] at h5 h6
    have hyk : |yv| = (my.toNat : ℝ) * 2 ^ (-(k : ℤ)) := by
      rw [hyv]; congr 2; push_cast [hkd, Nat.cast_sub (show ey.toNat ≤ 1075 by omega)]; ring
    -- `d = |ex - 1075| = q·2^k`, `my·q = 1075`
    have hd : (pxD ex).toNat ≤ 2110 := by
      unfold pxD; split_ifs with h
      · rw [bv_rsub_small (by norm_num) (by simp only [decide_eq_true_eq] at h; exact h.le)]; omega
      · rw [bv_sub_small (by norm_num) (by simp at h; omega)]; omega
    have hq : ((pxD ex >>> k).toNat : ℕ) = (pxD ex).toNat / 2 ^ k := bv_shr _ k
    have hqk : (pxD ex).toNat / 2 ^ k * 2 ^ k = (pxD ex).toNat := by
      have := congrArg BitVec.toNat h5
      rwa [bv_shl_small (by rw [hq]; exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)),
        hq] at this
    have hmq : my.toNat * ((pxD ex).toNat / 2 ^ k) = 1075 := by
      have := congrArg BitVec.toNat h6
      rwa [bv_mul_small (by rw [hq]; exact lt_of_le_of_lt (Nat.mul_le_mul h3.le
        ((Nat.div_le_self _ _).trans hd)) (by norm_num)), hq] at this
    -- the sign of `y` against that of `ex - 1075`
    have hsy01 : wy >>> 63 = 0#64 ∨ wy >>> 63 = 1#64 := by
      have : (wy >>> 63).toNat ≤ 1 := by rw [hsy]; omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h
      · left; exact BitVec.eq_of_toNat_eq h
      · right; exact BitVec.eq_of_toNat_eq h
    refine px_caseA (e := (ex.toNat : ℝ) - 1075) ?_ ?_
    · rw [hxv, ← Real.rpow_intCast]; push_cast; ring_nf
    have hreal : ((pxD ex).toNat : ℝ) * |yv| = 1075 := by
      rw [hyk, ← hqk]
      have h := congrArg (Nat.cast (R := ℝ)) hmq
      push_cast at h ⊢
      rw [zpow_neg, zpow_natCast]
      field_simp
      linarith only [h]
    by_cases hlt : ex.toNat < 1075
    · simp only [hlt, ite_true] at h4
      have hs0 : wy >>> 63 = 0#64 := by
        rcases hsy01 with h | h
        · exact h
        · rw [h] at h4; exact absurd h4 (by decide)
      have hyp : 0 ≤ yv := hys (by have := congrArg BitVec.toNat hs0; rw [hsy] at this; simp at this; omega)
      have hdv : ((pxD ex).toNat : ℝ) = 1075 - ex.toNat := by
        unfold pxD; rw [ite_eq_left (by simpa using hlt), bv_rsub_small (by norm_num) hlt.le]
        push_cast [Nat.cast_sub hlt.le]; ring
      rw [abs_of_nonneg hyp, hdv] at hreal
      linarith only [hreal]
    · simp only [hlt, ite_false] at h4
      have hs1 : wy >>> 63 = 1#64 := by
        rcases hsy01 with h | h
        · rw [h] at h4; exact absurd h4 (by decide)
        · exact h
      have hyn : yv ≤ 0 := hyneg (by have := congrArg BitVec.toNat hs1; rw [hsy] at this; simp at this; omega)
      have hdv : ((pxD ex).toNat : ℝ) = ex.toNat - 1075 := by
        unfold pxD; rw [ite_eq_right (by simpa using hlt), bv_sub_small (by norm_num) (by omega)]
        push_cast [Nat.cast_sub (not_lt.1 hlt)]; ring
      rw [abs_of_nonpos hyn, hdv] at hreal
      linarith only [hreal]
  · simp only [hA, decide_false, Bool.false_eq_true, ite_false] at hok ⊢
    set Q := pxQ mx ex my ey with hQ
    have qn : Q.n = if decide (ey.toNat < 1075) then my else my <<< ((ey - 1075#64).toNat % 64) := rfl
    have qk : Q.kk = if decide (ey.toNat < 1075) then 1075#64 - ey else 0#64 := rfl
    have qt : Q.t = ex + 13#64 := rfl
    have qm : Q.m = pxMulW Q.n Q.r5 pxJs Q.r5 := rfl
    have qA : Q.A = (Q.t >>> (Q.kk.toNat % 64)) * Q.n + 1075#64 := rfl
    have qB : Q.B = (1088#64 >>> (Q.kk.toNat % 64)) * Q.n := rfl
    unfold pxOKB pxOKBW at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      Bool.or_eq_true] at hok
    obtain ⟨hs, hyc, r0, r1, r2, r3, r4, hlow, hRT, hAB, hodd, hfin⟩ := hok
    -- `y = my·2^(ey-1075) ≥ 0`
    have hyp : 0 ≤ yv := hys (by have := congrArg BitVec.toNat hs; rw [hsy] at this; simp at this; omega)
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
            (Nat.pow_le_pow_right (by norm_num) (show ey.toNat - 1075 ≤ 5 by omega)) (by positivity))
            (by norm_num))
        refine ⟨Or.inr ⟨not_lt.1 hfr, by rw [qk]; rfl, hn⟩, hyc.2.2⟩
    obtain ⟨hsh, hn35⟩ := hshape
    have hk5 : Q.kk.toNat ≤ 5 := by rcases hsh with h | h <;> omega
    have hkm : Q.kk.toNat % 64 = Q.kk.toNat := Nat.mod_eq_of_lt (by omega)
    -- the roots
    have hroot : Q.r5.toNat ^ 2 ^ Q.kk.toNat = mx.toNat := pxRoots hk5 r0 r1 r2 r3 r4
    -- the exponent
    have ht : Q.t.toNat = ex.toNat + 13 := by rw [qt]; exact bv_add_small (by simp; omega)
    rw [hkm] at hlow qA qB
    have htk : Q.t.toNat % 2 ^ Q.kk.toNat = 0 := by
      rw [← bv_low Q.t (by omega), hlow]; rfl
    have hq : (Q.t >>> Q.kk.toNat).toNat = Q.t.toNat / 2 ^ Q.kk.toNat := bv_shr _ _
    have hc : (1088#64 >>> Q.kk.toNat).toNat = 1088 / 2 ^ Q.kk.toNat := bv_shr _ _
    have hAv : Q.A.toNat = Q.t.toNat / 2 ^ Q.kk.toNat * Q.n.toNat + 1075 := by
      rw [qA, bv_add_small, bv_mul_small, hq]
      · rfl
      · rw [hq]; exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.div_le_self _ _) hn35.le) (by omega)
      · rw [bv_mul_small, hq]
        · exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul (Nat.div_le_self _ _) hn35.le) _)
            (by simp; omega)
        · rw [hq]; exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.div_le_self _ _) hn35.le) (by omega)
    have hBv : Q.B.toNat = 1088 / 2 ^ Q.kk.toNat * Q.n.toNat := by
      rw [qB, bv_mul_small, hc]
      rw [hc]; exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.div_le_self _ _) hn35.le) (by norm_num)
    have hBA : Q.B.toNat ≤ Q.A.toNat := not_lt.1 hAB
    have hAB' : (Q.A - Q.B).toNat = Q.A.toNat - Q.B.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.2 hBA)
    -- `r^n`
    have hidx : (Q.n.setWidth 32).toNat % 64 = Q.n.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hidx] at hRT
    have hodd' : Q.m.toNat % 2 = 1 := by
      have := congrArg BitVec.toNat hodd
      rw [BitVec.toNat_and, show (1#64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at this
      exact this
    have hn1 : 1 ≤ Q.n.toNat := by
      by_contra h0
      have h0' : Q.n.toNat = 0 := by omega
      have : Q.r5.toNat = 0 := by
        have := not_lt.1 hRT; rw [h0'] at this
        have e : (pxRT.getD 0 0).toNat = 0 := rfl
        omega
      rw [qm, pxMulW_zero h0'] at hodd'
      omega
    have hr54 : Q.r5.toNat ^ Q.n.toNat < 2 ^ 54 :=
      lt_of_le_of_lt (Nat.pow_le_pow_left (not_lt.1 hRT) _) (pxRT_spec hn1 (by omega)).1
    have hm : Q.m.toNat = Q.r5.toNat ^ Q.n.toNat := by rw [qm]; exact pxMulW_spec hn1 (by omega) hr54
    -- the word
    have heb : Q.A.toNat - Q.B.toNat ≤ 2045 := by
      rcases hfin with h | h
      · have := congrArg BitVec.toNat h; rw [hAB'] at this; simp at this; omega
      · rw [hAB'] at h; omega
    have hw : (((Q.A - Q.B) <<< 52) + ((Q.m >>> 1) + ((Q.m >>> 1) &&& 1#64))).toNat =
        (Q.A.toNat - Q.B.toNat) * 2 ^ 52 + (Q.m.toNat / 2 + Q.m.toNat / 2 % 2) := by
      have h1 : ((Q.m >>> 1) &&& 1#64).toNat = Q.m.toNat / 2 % 2 := by
        rw [BitVec.toNat_and, bv_shr, show (1#64).toNat = 2 ^ 1 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]; rfl
      have hm2 : Q.m.toNat / 2 < 2 ^ 53 := by omega
      have h2 : ((Q.m >>> 1) + ((Q.m >>> 1) &&& 1#64)).toNat = Q.m.toNat / 2 + Q.m.toNat / 2 % 2 := by
        rw [bv_add_small, bv_shr, h1]
        · rfl
        · rw [bv_shr, h1]; simp; omega
      have h3 : ((Q.A - Q.B) <<< 52).toNat = (Q.A.toNat - Q.B.toNat) * 2 ^ 52 := by
        rw [bv_shl_small (by rw [hAB']; omega), hAB']
      rw [bv_add_small, h2, h3]
      rw [h2, h3]; omega
    show RN64 (ExecFloat.Binary.ofNatBits (((Q.A - Q.B) <<< 52) +
      ((Q.m >>> 1) + ((Q.m >>> 1) &&& 1#64))).toNat) _
    rw [hw]
    refine px_caseB_nat (mx := mx.toNat) (ex := ex.toNat) (my := my.toNat) (ey := ey.toNat)
      (kk := Q.kk.toNat) (n := Q.n.toNat) (r5 := Q.r5.toNat) (t := Q.t.toNat)
      (q := Q.t.toNat / 2 ^ Q.kk.toNat) (c := 1088 / 2 ^ Q.kk.toNat) (m := Q.m.toNat)
      hxv hyv ?_ hroot ht htk rfl rfl hm hodd' (by omega) hAv hBv hBA heb ?_
    · rcases hsh with ⟨a, b, c, d⟩ | ⟨a, b, c⟩
      · exact Or.inl ⟨a, b, c, d⟩
      · exact Or.inr ⟨a, b, c⟩
    · rcases hfin with h | h
      · right; have := congrArg BitVec.toNat h; rw [hAB'] at this; simpa using this
      · left; exact h.1

end Mathri.Pow
