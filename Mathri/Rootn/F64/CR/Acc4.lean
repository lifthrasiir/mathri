/-
The accurate words of `rootn` with the `n = -4` side test (`rtAcc4IR`, `rtAccIn4IR`), on the
same four words as `Mathri.Rootn.rtAccIR` (`W, n, dw, qw`), so that they drop into the cores'
`acc` parameter (`rtcMagWIR`, `rtiMagWIR`) unchanged:

    rootn_cr:  w = rootn_accurate_lin(W, n, dw, qw)                  (`rtAccIR`)
               w = paUnd and n = -4 → u = rootn_accurate_u_word(…) without the top bit
                                       (`rtAccUIR`: the upper neighbour of the midpoint),
                                       u if a·m^4 < 1 (the root above m), else u - 1
               otherwise           → w
    rootn_in:  w = rootn_accurate_in_lin(W, n, dw, qw)               (`rtAccInIR`)
               w ≥ 2^63 and n = -4 → z = w without the top bit; by `rootn_side4` on a, z:
                                       z ([z, z⁺]) for a·z^4 < 1, w (left to the exact check)
                                       for a·z^4 = 1, z - 1 ([z⁻, z]) for a·z^4 > 1
               otherwise           → w

`a`'s significand and exponent come from `W` (`aM`, `aE`), the midpoint's from `u` (`mdM`,
`mdE`), `z`'s from `z` (`pM`, `pE`). The models `rtAcc4W`, `rtAccIn4W` keep the side test as the
evaluation of its program `sd` (`Mathri.Rootn.side4IR`), as `Mathri.Compoundn.cnEqMid` does.

With these, `rootn_cr` and `rootn_in` never fail for `n = -4` (`rtAcc4_und`, `rtAccIn4_spec`).
-/
module

public import Mathri.Rootn.F64.CR.LinSide4
public import Mathri.Pow.F64.CR.Fn
import Mathri.IR.LinNoFail

@[expose] public section

namespace Mathri.Rootn

open Mathri.Pow Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Log2 (L64Words L64Inst L64AccData L64AccOK l64AccW)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The words in MathriIR -/

/-- The integer significand of a binary64 word `w < 2^63` (`pM`). -/
def wMIR {Γ : List Ty} (w : Exp Γ .u64) : Exp Γ .u64 :=
  .or (.and w (.word 0xfffffffffffff#64))
    (.ite (.ult (.shr w 52) (.word 1#64)) (.word 0#64) (.word 0x10000000000000#64))

/-- `max(e, 1) + 3021` (`pE`). -/
def wEIR {Γ : List Ty} (w : Exp Γ .u64) : Exp Γ .u64 :=
  .iadd (.ite (.ult (.shr w 52) (.word 1#64)) (.word 1#64) (.shr w 52)) (.word 3021#64)

/-- `a`'s significand from `W` (`aM`). -/
def aMIR {Γ : List Ty} (W : Exp Γ .u64) : Exp Γ .u64 :=
  wMIR (.and W (.word 0x7fffffffffffffff#64))

/-- `a`'s exponent `+ 4096` from `W` (`aE`). -/
def aEIR {Γ : List Ty} (W : Exp Γ .u64) : Exp Γ .u64 :=
  .isub (wEIR (.and W (.word 0x7fffffffffffffff#64))) (.imul (.shr W 63) (.word 52#64))

/-- The midpoint's odd integer below the word `u` (`mdM`). -/
def mdMIR {Γ : List Ty} (u : Exp Γ .u64) : Exp Γ .u64 :=
  .iadd (wMIR (.isub u (.word 1#64)))
    (.shlv (wMIR u)
      (.isub (.ite (.ult (.shr u 52) (.word 1#64)) (.word 1#64) (.shr u 52))
        (.ite (.ult (.shr (.isub u (.word 1#64)) 52) (.word 1#64)) (.word 1#64)
          (.shr (.isub u (.word 1#64)) 52))))

/-- The midpoint's exponent `+ 4096` (`mdE`). -/
def mdEIR {Γ : List Ty} (u : Exp Γ .u64) : Exp Γ .u64 :=
  .iadd (.ite (.ult (.shr (.isub u (.word 1#64)) 52) (.word 1#64)) (.word 1#64)
    (.shr (.isub u (.word 1#64)) 52)) (.word 3020#64)

/-- `K = 20480 - aE - 4·gE`, wrapping (`sdK`). -/
def sdKIR {Γ : List Ty} (W gE : Exp Γ .u64) : Exp Γ .u64 :=
  .isub (.isub (.word 20480#64) (aEIR W)) (.shl gE 2)

/-- The call of the side test on `Ma`, `Q`, `K`. -/
def side4CallIR (sd : Exp [.u64, .u64, .u64] .u64) {Γ : List Ty} (Ma Q K : Exp Γ .u64) :
    Exp Γ .u64 :=
  .call (ps := [.u64, .u64, .u64]) (params := ["Ma", "Q", "K"]) "rootn_side4" .dontCare sd
    (.tcons Ma (.tcons Q (.tcons K .tnil)))

/-! ## The programs -/

/-- The `n = -4` path of `rootn_cr`, on `[W, n, dw, qw]`. -/
def rtM4IR (D : PAccData) (sd : Exp [.u64, .u64, .u64] .u64) : Exp [.u64, .u64, .u64, .u64] .u64 :=
  .note (.rem "n = -4: decide on which side of the midpoint u the root a^(-1/4) lies, by") <|
  .note (.rem "the sign") <|
  .note (.rem "of a*m^4 - 1; u is the upper neighbour of the midpoint") <|
  .let_ "u" (.and (.call (ps := [.u64, .u64, .u64, .u64]) (params := ["qw", "dw", "n", "W"])
    "rootn_accurate_u_word" .dontCare
      (rtAccUIR D [.u64, .u64, .u64, .u64])
      (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))
    (.word 0x7fffffffffffffff#64))
  -- [u, W, n, dw, qw]
  (.ite (.eq (side4CallIR sd (aMIR (v# 1)) (mdMIR (v# 0)) (sdKIR (v# 1) (mdEIR (v# 0))))
      (.word 1#64))
    (v# 0) (.isub (v# 0) (.word 1#64)))

/-- **The accurate word of `rootn_cr`** with the side test, on `[W, n, dw, qw]`. -/
def rtAcc4IR (D : PAccData) (sd : Exp [.u64, .u64, .u64] .u64) :
    Exp [.u64, .u64, .u64, .u64] .u64 :=
  .note (.rem "Accurate result word; wUnd (undecided) with n = -4 is settled by an exact") <|
  .note (.rem "side test") <|
  .let_ "w" (.call (ps := [.u64, .u64, .u64, .u64]) (params := ["qw", "dw", "n", "W"])
    "rootn_accurate_lin" .dontCare
      (rtAccIR D [.u64, .u64, .u64, .u64])
      (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))
  -- [w, W, n, dw, qw]
  (.ite (.eq (v# 0) (.word wUnd))
    (.ite (.eq (v# 2) (.word 0xfffffffffffffffc#64))
      (.call (ps := [.u64, .u64, .u64, .u64]) (params := ["qw", "dw", "n", "W"]) "rootn_accurate_m4"
        .cold (rtM4IR D sd)
        (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) .tnil)))))
      (v# 0))
    (v# 0))

/-- **The accurate word of `rootn_in`** with the side test, on `[W, n, dw, qw]`. -/
def rtAccIn4IR (D : PAccData) (sd : Exp [.u64, .u64, .u64] .u64) :
    Exp [.u64, .u64, .u64, .u64] .u64 :=
  .note (.rem "Accurate interval word; bit 63 set means undecided: for n = -4 the exact") <|
  .note (.rem "side test") <|
  .note (.rem "picks [z, z+] or [z-, z], or leaves w to the exactness check") <|
  .let_ "w" (.call (ps := [.u64, .u64, .u64, .u64]) (params := ["qw", "dw", "n", "W"])
    "rootn_accurate_in_lin" .dontCare
      (rtAccInIR D [.u64, .u64, .u64, .u64])
      (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))
  -- [w, W, n, dw, qw]
  (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 0))
    (.ite (.eq (v# 2) (.word 0xfffffffffffffffc#64))
      (.let_ "z" (.and (v# 0) (.word 0x7fffffffffffffff#64))
      -- [z, w, W, n, dw, qw]
      (.let_ "s" (side4CallIR sd (aMIR (v# 2)) (wMIR (v# 0)) (sdKIR (v# 2) (wEIR (v# 0))))
      -- [s, z, w, W, n, dw, qw]
      (.ite (.eq (v# 0) (.word 1#64)) (v# 1)
        (.ite (.eq (v# 0) (.word 2#64)) (v# 2) (.isub (v# 1) (.word 1#64))))))
      (v# 0))
    (v# 0))

/-! ## The models -/

/-- `pM` on words. -/
def wMW (w : BitVec 64) : BitVec 64 :=
  (w &&& 0xfffffffffffff#64) |||
    (if decide ((w >>> 52).toNat < 1) then 0#64 else 0x10000000000000#64)

/-- `pE` on words. -/
def wEW (w : BitVec 64) : BitVec 64 :=
  (if decide ((w >>> 52).toNat < 1) then 1#64 else w >>> 52) + 3021#64

/-- `mdM` on words. -/
def mdMW (u : BitVec 64) : BitVec 64 :=
  wMW (u - 1#64) + wMW u <<< ((wEW u - wEW (u - 1#64)).toNat % 64)

/-- `mdE` on words. -/
def mdEW (u : BitVec 64) : BitVec 64 := wEW (u - 1#64) - 1#64

/-- `sdK` on words. -/
def sdKW (W gE : BitVec 64) : BitVec 64 :=
  20480#64 - (wEW (W &&& 0x7fffffffffffffff#64) - (W >>> 63) * 52#64) - gE <<< 2

section
variable (pool : ℕ → Binary32)

/-- The side test's word, by its program `sd`. -/
def side4W (sd : Exp [.u64, .u64, .u64] .u64) (Ma Q K : BitVec 64) : BitVec 64 :=
  sd.evalP pool (.cons K (.cons Q (.cons Ma .nil)))

/-- **`rtAcc4IR`'s word.** -/
def rtAcc4W (sd : Exp [.u64, .u64, .u64] .u64) (D : PAccData) (W n dw qw : BitVec 64) :
    BitVec 64 :=
  let w := ow (rtAcc D W.toNat n.toNat dw.toNat qw.toNat)
  if decide (w = wUnd) && decide (n = 0xfffffffffffffffc#64) then
    let u := ow (rtAccU D W.toNat n.toNat dw.toNat qw.toNat) &&& 0x7fffffffffffffff#64
    if decide (side4W pool sd (wMW (W &&& 0x7fffffffffffffff#64)) (mdMW u) (sdKW W (mdEW u)) =
        1#64) then u else u - 1#64
  else w

/-- **`rtAccIn4IR`'s word.** -/
def rtAccIn4W (sd : Exp [.u64, .u64, .u64] .u64) (D : PAccData) (W n dw qw : BitVec 64) :
    BitVec 64 :=
  let w := ow (rtAccIn D W.toNat n.toNat dw.toNat qw.toNat)
  if decide (0x7fffffffffffffff < w.toNat) && decide (n = 0xfffffffffffffffc#64) then
    let z := w &&& 0x7fffffffffffffff#64
    let s := side4W pool sd (wMW (W &&& 0x7fffffffffffffff#64)) (wMW z) (sdKW W (wEW z))
    if decide (s = 1#64) then z else if decide (s = 2#64) then w else z - 1#64
  else w

/-! ## The words -/

private theorem wMW_eq {w : BitVec 64} (_hw : w.toNat < 2 ^ 63) : wMW w = ow (pM w.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hp : pM w.toNat < 2 ^ 64 := by unfold pM; split_ifs <;> omega
  have h52 : (w >>> 52).toNat = w.toNat / 2 ^ 52 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hlo : (w &&& 0xfffffffffffff#64).toNat = w.toNat % 2 ^ 52 := by
    rw [BitVec.toNat_and, show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  unfold wMW
  rw [ow_toNat hp, BitVec.toNat_or, hlo, h52]
  unfold pM
  by_cases h : w.toNat / 2 ^ 52 = 0
  · rw [ite_eq_left (show decide (w.toNat / 2 ^ 52 < 1) = true by rw [h]; rfl), ite_eq_left h]
    simp
  · rw [ite_eq_right (show ¬ decide (w.toNat / 2 ^ 52 < 1) = true by
      rw [decide_eq_true_eq]; omega), ite_eq_right h]
    have e := Nat.two_pow_add_eq_or_of_lt (show w.toNat % 2 ^ 52 < 2 ^ 52 by omega) 1
    rw [Nat.mul_one] at e
    rw [show (0x10000000000000#64).toNat = 2 ^ 52 from rfl, Nat.lor_comm, ← e, Nat.add_comm]

private theorem wEW_eq {w : BitVec 64} (hw : w.toNat < 2 ^ 63) : wEW w = ow (pE w.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hp : pE w.toNat < 2 ^ 64 := by unfold pE; omega
  have h52 : (w >>> 52).toNat = w.toNat / 2 ^ 52 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold wEW
  rw [ow_toNat hp, BitVec.toNat_add, show (3021#64).toNat = 3021 from rfl]
  unfold pE
  split_ifs with h
  · rw [decide_eq_true_eq, h52] at h
    rw [show (1#64).toNat = 1 from rfl]; omega
  · rw [decide_eq_true_eq, h52] at h
    rw [h52]; omega

private theorem ow_word (w : BitVec 64) : ow w.toNat = w :=
  BitVec.eq_of_toNat_eq (ow_toNat w.isLt)

private theorem pred_toNat {u : BitVec 64} (h1 : 1 ≤ u.toNat) : (u - 1#64).toNat = u.toNat - 1 := by
  have := u.isLt
  rw [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl]; omega

private theorem mdMW_eq {u : BitVec 64} (h1 : 1 ≤ u.toNat) (h2 : u.toNat ≤ 0x7ff0000000000000) :
    mdMW u = ow (mdM u.toNat) := by
  have hp := pred_toNat h1
  have hu : u.toNat < 2 ^ 63 := by omega
  have hu1 : (u - 1#64).toNat < 2 ^ 63 := by omega
  have hE1 : pE (u.toNat - 1) < 2 ^ 64 := by unfold pE; omega
  have hE : pE u.toNat < 2 ^ 64 := by unfold pE; omega
  have hle : pE (u.toNat - 1) ≤ pE u.toNat := by
    unfold pE
    have := Nat.div_le_div_right (c := 2 ^ 52) (show u.toNat - 1 ≤ u.toNat by omega)
    omega
  have hsh : pE u.toNat - pE (u.toNat - 1) =
      max (u.toNat / 2 ^ 52) 1 - max ((u.toNat - 1) / 2 ^ 52) 1 := by unfold pE; omega
  have hsh1 : max (u.toNat / 2 ^ 52) 1 - max ((u.toNat - 1) / 2 ^ 52) 1 ≤ 1 := by omega
  have hpm : ∀ v : ℕ, pM v < 2 ^ 53 := fun v => by unfold pM; split_ifs <;> omega
  have hsum : pM (u.toNat - 1) + pM u.toNat * 2 ^ (pE u.toNat - pE (u.toNat - 1)) < 2 ^ 55 := by
    have h3 : 2 ^ (pE u.toNat - pE (u.toNat - 1)) ≤ 2 ^ 1 :=
      Nat.pow_le_pow_right (by norm_num) (by rw [hsh]; exact hsh1)
    have h4 := Nat.mul_le_mul (hpm u.toNat).le h3
    have h5 := hpm (u.toNat - 1)
    omega
  unfold mdMW mdM
  rw [wMW_eq hu1, wMW_eq hu, wEW_eq hu1, wEW_eq hu, hp, ← hsh]
  apply BitVec.eq_of_toNat_eq
  have hsub : (ow (pE u.toNat) - ow (pE (u.toNat - 1))).toNat % 64 =
      pE u.toNat - pE (u.toNat - 1) := by
    rw [BitVec.toNat_sub, ow_toNat hE, ow_toNat hE1]; omega
  have hmul : pM u.toNat * 2 ^ (pE u.toNat - pE (u.toNat - 1)) < 2 ^ 64 := by omega
  have hpm1 := hpm (u.toNat - 1)
  have hpm2 := hpm u.toNat
  rw [BitVec.toNat_add, hsub, BitVec.toNat_shiftLeft, ow_toNat (show pM (u.toNat - 1) < 2 ^ 64 by
    omega), ow_toNat (show pM u.toNat < 2 ^ 64 by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt hmul,
    ow_toNat (show _ < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]

private theorem mdEW_eq {u : BitVec 64} (h1 : 1 ≤ u.toNat) (h2 : u.toNat ≤ 0x7ff0000000000000) :
    mdEW u = ow (mdE u.toNat) := by
  have hp := pred_toNat h1
  have hu1 : (u - 1#64).toNat < 2 ^ 63 := by omega
  have hE1 : pE (u.toNat - 1) < 2 ^ 64 := by unfold pE; omega
  have h3 : 3022 ≤ pE (u.toNat - 1) := by unfold pE; omega
  have e : mdE u.toNat = pE (u.toNat - 1) - 1 := by unfold mdE pE; omega
  unfold mdEW
  rw [wEW_eq hu1, hp, e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, ow_toNat hE1, ow_toNat (show pE (u.toNat - 1) - 1 < 2 ^ 64 by omega),
    show (1#64).toNat = 1 from rfl]
  omega

private theorem sdKW_eq (W : BitVec 64) {gE : ℕ} (hg : gE ≤ 5200) :
    sdKW W (ow gE) = ow (sdK W.toNat gE) := by
  apply BitVec.eq_of_toNat_eq
  have hm : (W &&& 0x7fffffffffffffff#64).toNat = W.toNat % 2 ^ 63 := by
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hW := W.isLt
  have h63 : (W >>> 63).toNat = W.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hpE : 3022 ≤ pE (W.toNat % 2 ^ 63) ∧ pE (W.toNat % 2 ^ 63) ≤ 5068 := by unfold pE; omega
  have hlt : sdK W.toNat gE < 2 ^ 64 := by unfold sdK; omega
  have hgE : (ow gE).toNat = gE := ow_toNat (by omega)
  unfold sdKW
  rw [wEW_eq (by omega), hm, ow_toNat hlt]
  unfold sdK aE
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_shiftLeft, hgE,
    BitVec.toNat_mul, h63, ow_toNat (show pE (W.toNat % 2 ^ 63) < 2 ^ 64 by omega),
    Nat.shiftLeft_eq, show (20480#64).toNat = 20480 from rfl, show (52#64).toNat = 52 from rfl]
  omega

/-! ## The programs compute the models -/

/-- **`rtAcc4IR` computes its model**, with `rtAccIR_eval`'s bound on `rtT`. -/
theorem rtAcc4IR_eval {D : PAccData} (hL : paLinOK D = true)
    (sd : Exp [.u64, .u64, .u64] .u64)
    {W n dw qw : BitVec 64} (hP : RtPre D W.toNat) (hw : RtWords (rtN n.toNat) dw.toNat qw.toNat)
    (hT : rtT (paLog D W.toNat).1 (paLog D W.toNat).2 (rtN n.toNat) dw.toNat qw.toNat <
      2 ^ 267) :
    (rtAcc4IR D sd).evalP pool (.cons W (.cons n (.cons dw (.cons qw .nil)))) =
      rtAcc4W pool sd D W n dw qw := by
  have h1 : (rtAccIR D [.u64, .u64, .u64, .u64]).evalP pool
      (.cons W (.cons n (.cons dw (.cons qw .nil)))) =
        ow (rtAcc D W.toNat n.toNat dw.toNat qw.toNat) :=
    rtAccIR_eval pool hL _ (wx := W) (wn := n) (wd := dw) (wq := qw) rfl rfl rfl rfl hP hw hT
  have h2 : (rtAccUIR D [.u64, .u64, .u64, .u64]).evalP pool
      (.cons W (.cons n (.cons dw (.cons qw .nil)))) =
        ow (rtAccU D W.toNat n.toNat dw.toNat qw.toNat) :=
    rtAccUIR_eval pool hL _ (wx := W) (wn := n) (wd := dw) (wq := qw) rfl rfl rfl rfl hP hw hT
  unfold rtAcc4IR rtM4IR rtAcc4W side4W
  generalize rtAccIR D [.u64, .u64, .u64, .u64] = A at h1 ⊢
  generalize rtAccUIR D [.u64, .u64, .u64, .u64] = B at h2 ⊢
  generalize rtAcc D W.toNat n.toNat dw.toNat qw.toNat = a at h1 ⊢
  generalize rtAccU D W.toNat n.toNat dw.toNat qw.toNat = b at h2 ⊢
  simp only [side4CallIR, sdKIR, mdEIR, mdMIR, aMIR, aEIR, wEIR, wMIR,
    Exp.evalP, Env.get, Env.pushT, List.reverseAux, h1, h2]
  unfold sdKW mdEW mdMW wEW wMW
  have e1 : ∀ p q : BitVec 64, p + 3021#64 - (q + 3021#64) = p - q := fun p q =>
    add_sub_add_right_eq_sub p q 3021#64
  have e2 : ∀ p : BitVec 64, p + 3021#64 - 1#64 = p + 3020#64 := fun p => by
    rw [add_sub_assoc]; rfl
  simp only [e1, e2, show (1#64).toNat = 1 from rfl, Bool.and_eq_true, decide_eq_true_eq, ite_and]

/-- **`rtAccIn4IR` computes its model**, with `rtAccInIR_eval`'s bound on `rtT`. -/
theorem rtAccIn4IR_eval {D : PAccData} (hL : paLinOK D = true)
    (sd : Exp [.u64, .u64, .u64] .u64)
    {W n dw qw : BitVec 64} (hP : RtPre D W.toNat) (hw : RtWords (rtN n.toNat) dw.toNat qw.toNat)
    (hT : rtT (paLog D W.toNat).1 (paLog D W.toNat).2 (rtN n.toNat) dw.toNat qw.toNat <
      2 ^ 267) :
    (rtAccIn4IR D sd).evalP pool (.cons W (.cons n (.cons dw (.cons qw .nil)))) =
      rtAccIn4W pool sd D W n dw qw := by
  have h1 : (rtAccInIR D [.u64, .u64, .u64, .u64]).evalP pool
      (.cons W (.cons n (.cons dw (.cons qw .nil)))) =
        ow (rtAccIn D W.toNat n.toNat dw.toNat qw.toNat) :=
    rtAccInIR_eval pool hL _ (wx := W) (wn := n) (wd := dw) (wq := qw) rfl rfl rfl rfl hP hw hT
  unfold rtAccIn4IR rtAccIn4W side4W
  generalize rtAccInIR D [.u64, .u64, .u64, .u64] = A at h1 ⊢
  generalize rtAccIn D W.toNat n.toNat dw.toNat qw.toNat = a at h1 ⊢
  simp only [side4CallIR, sdKIR, aMIR, aEIR, wEIR, wMIR, Exp.evalP, Env.get,
    Env.pushT, List.reverseAux, h1]
  unfold sdKW wEW wMW
  simp only [show (1#64).toNat = 1 from rfl, Bool.and_eq_true, decide_eq_true_eq, ite_and]
  rfl

theorem rtAcc4IR_fails (D : PAccData) {sd : Exp [.u64, .u64, .u64] .u64}
    (hsd : ∀ ρ, sd.failsP pool ρ = false) (ρ : Env [.u64, .u64, .u64, .u64]) :
    (rtAcc4IR D sd).failsP pool ρ = false := by
  have h2 : ∀ ρ' : Env [.u64, .u64, .u64, .u64],
      (rtAccUIR D [.u64, .u64, .u64, .u64]).failsP pool ρ' = false := fun ρ' =>
    rtAccUIR_fails pool D ρ'
  have h3 : ∀ ρ', (rtAccIR D [.u64, .u64, .u64, .u64]).failsP pool ρ' = false := fun ρ' =>
    Exp.failsP_of_hasFail _ _ (Mathri.IR.Lin.compile_nf _ (fun _ _ h => h) _ _ _) ρ'
  simp only [rtAcc4IR, rtM4IR, side4CallIR, sdKIR, mdEIR, mdMIR, aMIR, aEIR, wEIR, wMIR,
    Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, h2, h3, hsd, ite_self,
    Bool.or_false]

theorem rtAccIn4IR_fails (D : PAccData) {sd : Exp [.u64, .u64, .u64] .u64}
    (hsd : ∀ ρ, sd.failsP pool ρ = false) (ρ : Env [.u64, .u64, .u64, .u64]) :
    (rtAccIn4IR D sd).failsP pool ρ = false := by
  have h3 : ∀ ρ', (rtAccInIR D [.u64, .u64, .u64, .u64]).failsP pool ρ' = false := fun ρ' =>
    Exp.failsP_of_hasFail _ _ (Mathri.IR.Lin.compile_nf _ (fun _ _ h => h) _ _ _) ρ'
  simp only [rtAccIn4IR, side4CallIR, sdKIR, aMIR, aEIR, wEIR, wMIR, Exp.failsP, Exp.evalP,
    Env.get, Env.pushT, List.reverseAux, h3, hsd, ite_self, Bool.or_false]

/-! ## What the words are -/

/-- `-4` as a word. -/
private theorem toInt_m4 {n : BitVec 64} : n = 0xfffffffffffffffc#64 ↔ n.toInt = -4 := by
  constructor
  · rintro rfl; decide
  · intro h; exact BitVec.toInt_inj.1 (h.trans (by decide))

/-- The midpoint below the word `u` is a midpoint. -/
private theorem mid_isMid {u : ℕ} (h1 : 1 ≤ u) (h2 : u ≤ 0x7ff0000000000000) :
    IsMid64 (mdM u * (2 : ℝ) ^ ((mdE u : ℤ) - 4096)) := by
  refine ⟨pM (u - 1), max ((u - 1) / 2 ^ 52) 1 - 1, ?_, by omega, ?_, ?_⟩
  · unfold pM; split_ifs <;> omega
  · unfold pM
    by_cases h : (u - 1) / 2 ^ 52 = 0
    · right; rw [h]; rfl
    · left; rw [ite_eq_right h]; omega
  · rw [mdM_eq h1]
    congr 2
    unfold mdE; omega

/-- The side test's word on `a`'s words and `G = Q·2^(gE - 4096)`. -/
private theorem side4W_eq {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {Q gE : ℕ}
    (hQ : 0 < Q) (hQ' : Q < 2 ^ 55) (hg1 : 3000 ≤ gE) (hg2 : gE ≤ 5200) :
    ∃ s : ℕ, s ≤ 2 ∧
      side4W pool side4IR (wMW (ow (l64AccW x) &&& 0x7fffffffffffffff#64)) (ow Q)
        (sdKW (ow (l64AccW x)) (ow gE)) = ow s ∧
      (s = 1 ↔ val x * ((Q : ℝ) * (2 : ℝ) ^ ((gE : ℤ) - 4096)) ^ 4 < 1) ∧
      (s = 2 ↔ val x * ((Q : ℝ) * (2 : ℝ) ^ ((gE : ℤ) - 4096)) ^ 4 = 1) := by
  obtain ⟨hv, hM0, hM53, hE1, hE2⟩ := aM_aE_val hx hpos
  have hW : l64AccW x < 2 ^ 64 := by unfold l64AccW; exact BitVec.isLt _
  have hWn : (ow (l64AccW x)).toNat = l64AccW x := ow_toNat hW
  have hm : (ow (l64AccW x) &&& 0x7fffffffffffffff#64).toNat = l64AccW x % 2 ^ 63 := by
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hWn]
  have hMa : wMW (ow (l64AccW x) &&& 0x7fffffffffffffff#64) = ow (aM (l64AccW x)) := by
    rw [wMW_eq (by omega), hm]; rfl
  have hMt : (ow (aM (l64AccW x))).toNat = aM (l64AccW x) := ow_toNat (by omega)
  have hQt : (ow Q).toNat = Q := ow_toNat (by omega)
  have hKlt : sdK (l64AccW x) gE < 2 ^ 64 := by unfold sdK; omega
  refine ⟨side4N (aM (l64AccW x)) Q (sdK (l64AccW x) gE), ?_, ?_,
    side4N_spec hv hM0 hM53 hE1 hE2 hQ hQ' hg1 hg2⟩
  · unfold side4N; split_ifs <;> omega
  · unfold side4W
    rw [hMa, sdKW_eq _ hg2, hWn, side4IR_eval pool (by rw [hMt]; exact hM53)
      (by rw [hQt]; exact hQ'), hMt, hQt, ow_toNat hKlt]

/-- The `u` of an undecided `rootn_cr` word: the upper neighbour of the midpoint near the root. -/
private theorem rtU_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {n dw qw : BitVec 64}
    (hw : RtWords (rtN n.toNat) dw.toNat qw.toNat)
    (hu : rtAcc D (l64AccW x) n.toNat dw.toNat qw.toNat = paUnd) :
    ∃ v : ℕ, ow (rtAccU D (l64AccW x) n.toNat dw.toNat qw.toNat) &&& 0x7fffffffffffffff#64 =
        ow v ∧ 1 ≤ v ∧ v ≤ 0x7ff0000000000000 ∧
      |val x ^ ((1 : ℝ) / n.toInt) - mdM v * (2 : ℝ) ^ ((mdE v : ℤ) - 4096)| <
        val x ^ ((1 : ℝ) / n.toInt) / 2 ^ 248 := by
  have h := rt_near hI hDL hD hRn hx hpos hw
  have hm := paOutU_mid h.1 h.2 hu
  obtain ⟨hm1, hm2, hm3⟩ := hm
  change 2 ^ 63 + 1 ≤ rtAccU D (l64AccW x) n.toNat dw.toNat qw.toNat at hm1
  change rtAccU D (l64AccW x) n.toNat dw.toNat qw.toNat - 2 ^ 63 ≤ _ at hm2
  change |_ - (val (ExecFloat.Binary.ofNatBits
        (rtAccU D (l64AccW x) n.toNat dw.toNat qw.toNat - 2 ^ 63 - 1) : Binary64) +
      (if rtAccU D (l64AccW x) n.toNat dw.toNat qw.toNat - 2 ^ 63 = 0x7ff0000000000000 then
        (2 : ℝ) ^ (1024 : ℤ)
      else val (ExecFloat.Binary.ofNatBits
        (rtAccU D (l64AccW x) n.toNat dw.toNat qw.toNat - 2 ^ 63) : Binary64))) / 2| < _ at hm3
  generalize rtAccU D (l64AccW x) n.toNat dw.toNat qw.toNat = U at hm1 hm2 hm3 ⊢
  refine ⟨U - 2 ^ 63, ?_, by omega, hm2, ?_⟩
  · have hU : U < 2 ^ 64 := by omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, ow_toNat hU, ow_toNat (by omega)]
    omega
  · rwa [(mid_val (by omega) hm2).1] at hm3

/-- **`rootn_cr`'s accurate word with the side test** is `RN(a^(1/n))` unless it is `paUnd`. -/
theorem rtAcc4_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {n dw qw : BitVec 64}
    (hw : RtWords (rtN n.toNat) dw.toNat qw.toNat)
    (hne : rtAcc4W pool side4IR D (ow (l64AccW x)) n dw qw ≠ wUnd) :
    RN64 (ExecFloat.Binary.ofNatBits (rtAcc4W pool side4IR D (ow (l64AccW x)) n dw qw).toNat)
      (val x ^ ((1 : ℝ) / n.toInt)) := by
  have hWn : (ow (l64AccW x)).toNat = l64AccW x :=
    ow_toNat (by unfold l64AccW; exact BitVec.isLt _)
  have hund : ow (rtAcc D (l64AccW x) n.toNat dw.toNat qw.toNat) = wUnd ↔
      rtAcc D (l64AccW x) n.toNat dw.toNat qw.toNat = paUnd := by
    constructor
    · intro h
      by_contra h'
      have h1 := (rtAcc_spec hI hDL hD hRn hx hpos hw h').1
      have h2 := congrArg BitVec.toNat h
      rw [ow_toNat h1, show wUnd.toNat = paUnd from rfl] at h2
      exact h' h2
    · intro h; rw [h]; rfl
  unfold rtAcc4W at hne ⊢
  rw [hWn] at hne ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hne ⊢
  by_cases hc : ow (rtAcc D (l64AccW x) n.toNat dw.toNat qw.toNat) = wUnd ∧
      n = 0xfffffffffffffffc#64
  case neg =>
    rw [ite_eq_right hc] at hne ⊢
    have h : rtAcc D (l64AccW x) n.toNat dw.toNat qw.toNat ≠ paUnd := fun h => hne (hund.2 h)
    have h1 := rtAcc_spec hI hDL hD hRn hx hpos hw h
    rw [ow_toNat h1.1]; exact h1.2
  case pos =>
    rw [ite_eq_left hc]
    have hu := hund.1 hc.1
    obtain ⟨v, hv, hv1, hv2, hnear⟩ := rtU_spec hI hDL hD hRn hx hpos hw hu
    have hn4 : n.toInt = -4 := toInt_m4.1 hc.2
    obtain ⟨hmv, hmd0, hmd55, hmE1, hmE2⟩ := mid_val hv1 hv2
    have hne' := rt_noMid hx hpos (n := n.toInt) (by rw [hn4]; decide) (mid_isMid hv1 hv2)
    have hvt : (ow v).toNat = v := ow_toNat (by omega)
    obtain ⟨s, hs3, hsw, hs1, -⟩ := side4W_eq pool hx hpos (Q := mdM v) (gE := mdE v) hmd0
      hmd55 (by omega) (by omega)
    have eM : mdMW (ow v) = ow (mdM v) := by
      rw [mdMW_eq (by rw [hvt]; exact hv1) (by rw [hvt]; exact hv2), hvt]
    have eE : mdEW (ow v) = ow (mdE v) := by
      rw [mdEW_eq (by rw [hvt]; exact hv1) (by rw [hvt]; exact hv2), hvt]
    have hr : 0 < val x ^ ((1 : ℝ) / n.toInt) := Real.rpow_pos_of_pos hpos _
    have hm4 : val x * ((mdM v : ℝ) * (2 : ℝ) ^ ((mdE v : ℤ) - 4096)) ^ 4 < 1 ↔
        (mdM v : ℝ) * (2 : ℝ) ^ ((mdE v : ℤ) - 4096) < val x ^ ((1 : ℝ) / n.toInt) := by
      rw [hn4]
      exact m4_iff hpos (mul_pos (by exact_mod_cast hmd0) (by positivity))
    have hrt := rt_m4_cr hv1 hv2 hr (by rw [hmv]; exact hnear) (by rw [hmv]; exact hne')
    dsimp only at hrt
    rw [hmv] at hrt
    simp only [← hm4, ← hs1] at hrt
    have e1 : ow s = 1#64 ↔ s = 1 := by
      constructor
      · intro h
        have := congrArg BitVec.toNat h
        rw [ow_toNat (by omega)] at this; exact this
      · rintro rfl; rfl
    rw [hv, eM, eE, hsw]
    simp only [e1]
    split_ifs with hs
    · rw [ite_eq_left hs] at hrt
      rw [hvt]; exact hrt
    · rw [ite_eq_right hs] at hrt
      rw [pred_toNat (by rw [hvt]; exact hv1), hvt]; exact hrt

/-- **`n = -4` never leaves `paUnd`.** -/
theorem rtAcc4_und {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {n dw qw : BitVec 64}
    (hw : RtWords (rtN n.toNat) dw.toNat qw.toNat)
    (hu : rtAcc4W pool side4IR D (ow (l64AccW x)) n dw qw = wUnd) :
    rtAcc D (l64AccW x) n.toNat dw.toNat qw.toNat = paUnd ∧ n.toInt ≠ -4 := by
  have hWn : (ow (l64AccW x)).toNat = l64AccW x :=
    ow_toNat (by unfold l64AccW; exact BitVec.isLt _)
  have hund : ow (rtAcc D (l64AccW x) n.toNat dw.toNat qw.toNat) = wUnd →
      rtAcc D (l64AccW x) n.toNat dw.toNat qw.toNat = paUnd := by
    intro h
    by_contra h'
    have h1 := (rtAcc_spec hI hDL hD hRn hx hpos hw h').1
    have h2 := congrArg BitVec.toNat h
    rw [ow_toNat h1, show wUnd.toNat = paUnd from rfl] at h2
    exact h' h2
  unfold rtAcc4W at hu
  rw [hWn] at hu
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
  by_cases hc : ow (rtAcc D (l64AccW x) n.toNat dw.toNat qw.toNat) = wUnd ∧
      n = 0xfffffffffffffffc#64
  case neg =>
    rw [ite_eq_right hc] at hu
    have h := hund hu
    refine ⟨h, fun hn => hc ⟨?_, toInt_m4.2 hn⟩⟩
    rw [h]; rfl
  case pos =>
    rw [ite_eq_left hc] at hu
    obtain ⟨v, hv, hv1, hv2, -⟩ := rtU_spec hI hDL hD hRn hx hpos hw (hund hc.1)
    rw [hv] at hu
    have hvt : (ow v).toNat = v := ow_toNat (by omega)
    have e : wUnd.toNat = 2 ^ 64 - 1 := rfl
    split_ifs at hu
    · have h2 := congrArg BitVec.toNat hu
      rw [hvt, e] at h2; omega
    · have h2 := congrArg BitVec.toNat hu
      rw [pred_toNat (by rw [hvt]; exact hv1), hvt, e] at h2; omega

/-- **`rootn_in`'s accurate word with the side test**: below `2^63` an enclosure word; from `2^63`
`rtAccIn`'s own word (a binary64 `z` within `2^-248` of `a^(1/n)`), and for `n = -4`, `z` is the
root. -/
theorem rtAccIn4_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {n dw qw : BitVec 64}
    (hw : RtWords (rtN n.toNat) dw.toNat qw.toNat) :
    let w := rtAccIn4W pool side4IR D (ow (l64AccW x)) n dw qw
    (w.toNat < 2 ^ 63 → InN64 w.toNat (val x ^ ((1 : ℝ) / n.toInt))) ∧
      (2 ^ 63 ≤ w.toNat → w.toNat = rtAccIn D (l64AccW x) n.toNat dw.toNat qw.toNat ∧
        (n.toInt = -4 → val x ^ ((1 : ℝ) / n.toInt) =
          val (ExecFloat.Binary.ofNatBits (w.toNat - 2 ^ 63) : Binary64))) := by
  intro w
  have hWn : (ow (l64AccW x)).toNat = l64AccW x :=
    ow_toNat (by unfold l64AccW; exact BitVec.isLt _)
  have hin := rtAccIn_spec hI hDL hD hRn hx hpos hw
  have hlt : rtAccIn D (l64AccW x) n.toNat dw.toNat qw.toNat < 2 ^ 64 := by
    rcases lt_or_ge (rtAccIn D (l64AccW x) n.toNat dw.toNat qw.toNat) (2 ^ 63) with h | h
    · omega
    · have := (hin.2 h).1; omega
  have hwn : (ow (rtAccIn D (l64AccW x) n.toNat dw.toNat qw.toNat)).toNat =
      rtAccIn D (l64AccW x) n.toNat dw.toNat qw.toNat := ow_toNat hlt
  have hr : 0 < val x ^ ((1 : ℝ) / n.toInt) := Real.rpow_pos_of_pos hpos _
  by_cases hc : 2 ^ 63 ≤ rtAccIn D (l64AccW x) n.toNat dw.toNat qw.toNat ∧ n.toInt = -4
  case neg =>
    have e : w = ow (rtAccIn D (l64AccW x) n.toNat dw.toNat qw.toNat) := by
      show rtAccIn4W pool side4IR D (ow (l64AccW x)) n dw qw = _
      unfold rtAccIn4W
      rw [hWn]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      rw [hwn] at h1
      exact hc ⟨by omega, toInt_m4.1 h2⟩
    rw [e, hwn]
    exact ⟨hin.1, fun h => ⟨rfl, fun hn => absurd ⟨h, hn⟩ hc⟩⟩
  case pos =>
    obtain ⟨hc1, hn4⟩ := hc
    obtain ⟨hz, hnear⟩ := hin.2 hc1
    obtain ⟨z, hzd⟩ : ∃ z, rtAccIn D (l64AccW x) n.toNat dw.toNat qw.toNat - 2 ^ 63 = z :=
      ⟨_, rfl⟩
    rw [hzd] at hz hnear
    have hzw : ow (rtAccIn D (l64AccW x) n.toNat dw.toNat qw.toNat) &&& 0x7fffffffffffffff#64 =
        ow z := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, hwn, ow_toNat (show z < 2 ^ 64 by omega)]
      omega
    have hzt : (ow z).toNat = z := ow_toNat (by omega)
    have hz1 : 1 ≤ z := by
      rcases Nat.eq_zero_or_pos z with h | h
      · rw [h, val_w0.2, sub_zero, abs_of_pos hr] at hnear
        exact absurd (hnear.trans_le (div_le_self hr.le (by norm_num))) (lt_irrefl _)
      · exact h
    have hpM : 0 < pM z ∧ pM z < 2 ^ 55 := by unfold pM; split_ifs <;> omega
    have hpE : 3000 ≤ pE z ∧ pE z ≤ 5200 := by unfold pE; omega
    obtain ⟨s, hs2, hsw, hs1, hseq⟩ := side4W_eq pool hx hpos (Q := pM z) (gE := pE z) hpM.1
      hpM.2 hpE.1 hpE.2
    have hzv : (ow z).toNat < 2 ^ 63 := by rw [hzt]; omega
    have eM : wMW (ow z) = ow (pM z) := by rw [wMW_eq hzv, hzt]
    have eE : wEW (ow z) = ow (pE z) := by rw [wEW_eq hzv, hzt]
    have eG : val (ExecFloat.Binary.ofNatBits z : Binary64) =
        pM z * (2 : ℝ) ^ ((pE z : ℤ) - 4096) := pM_pE_val hz
    have hG0 : 0 < (pM z : ℝ) * (2 : ℝ) ^ ((pE z : ℤ) - 4096) :=
      mul_pos (by exact_mod_cast hpM.1) (by positivity)
    have hlt' : val x * ((pM z : ℝ) * (2 : ℝ) ^ ((pE z : ℤ) - 4096)) ^ 4 < 1 ↔
        val (ExecFloat.Binary.ofNatBits z : Binary64) < val x ^ ((1 : ℝ) / n.toInt) := by
      rw [eG, hn4]; exact m4_iff hpos hG0
    have heq' : val x * ((pM z : ℝ) * (2 : ℝ) ^ ((pE z : ℤ) - 4096)) ^ 4 = 1 ↔
        val x ^ ((1 : ℝ) / n.toInt) = val (ExecFloat.Binary.ofNatBits z : Binary64) := by
      rw [eG, hn4]; exact m4_eq_iff hpos hG0
    have e1 : ∀ k : ℕ, k < 3 → (ow s = ow k ↔ s = k) := by
      intro k hk
      constructor
      · intro h
        have := congrArg BitVec.toNat h
        rwa [ow_toNat (by omega), ow_toNat (by omega)] at this
      · rintro rfl; rfl
    have e : w = if s = 1 then ow z else if s = 2 then
        ow (rtAccIn D (l64AccW x) n.toNat dw.toNat qw.toNat) else ow z - 1#64 := by
      show rtAccIn4W pool side4IR D (ow (l64AccW x)) n dw qw = _
      unfold rtAccIn4W
      rw [hWn]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [ite_eq_left ⟨by rw [hwn]; omega, toInt_m4.2 hn4⟩, hzw, eM, eE, hsw]
      exact if_congr (e1 1 (by norm_num)) rfl (if_congr (e1 2 (by norm_num)) rfl rfl)
    have hrt := fun h => rt_m4_in hz hr hnear h
    rw [e]
    split_ifs with h1 h2
    · rw [hzt]
      have h := hlt'.1 (hs1.1 h1)
      have h3 := hrt h.ne'
      rw [ite_eq_left h] at h3
      exact ⟨fun _ => h3, fun h => absurd h (by omega)⟩
    · rw [hwn]
      refine ⟨fun h => absurd h (by omega), fun _ => ⟨rfl, fun _ => ?_⟩⟩
      rw [hzd]; exact heq'.1 (hseq.1 h2)
    · have h3 : (ow z - 1#64).toNat = z - 1 := by
        rw [pred_toNat (by rw [hzt]; exact hz1), hzt]
      rw [h3]
      have hne : val x ^ ((1 : ℝ) / n.toInt) ≠ val (ExecFloat.Binary.ofNatBits z : Binary64) :=
        fun h => h2 (hseq.2 (heq'.2 h))
      have h4 := hrt hne
      rw [ite_eq_right (fun h => h1 (hs1.2 (hlt'.2 h)))] at h4
      exact ⟨fun _ => h4, fun h => absurd h (by omega)⟩

end

end Mathri.Rootn
