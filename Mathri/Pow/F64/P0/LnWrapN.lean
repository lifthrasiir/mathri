/-
**`pown_p0` with FMA on the natural-logarithm fast path** of `pow_p0` (`Mathri.Pow.F64.Ln.pfFastIR`).

The core `pfnMagW` runs `pfT` and `pfE` on `y = n` as a binary64 (exact) on `pq64FastNCRW` (positive
normal `x ≠ 1`, `0 < |n| ≤ 2^53`) and `|th| < 1012`, and the core of `pown_p0` (`pnMagW false`)
otherwise. `pfnFastIR` inlines the fast path and calls the shell `pownIR` around `pfnMagW` for
everything else.

* `pfnMagW_p0`: the core's word is below `2^63` and within an ulp of `|x|^n`;
* `pown_p0f`: `PownSpec64` at `p = 0`, with no axiom;
* `pfnFast_run`: the program computes `pownG pfnMagW`.
-/
module

public import Mathri.Pow.F64.P0.LnWrap
public import Mathri.Pow.F64.CR.FnN
public import Mathri.Pow.F64.P0.SpecN
public import Mathri.F64.Cvt
import Mathri.Pow.F64.P0.LnT
import Mathri.Pow.F64.P0.LnExp
import Mathri.Pow.F64.CR.SpecN
import Mathri.Pow.F64.Core
import Mathri.Pow.F64.Shell
import Mathri.Pow.F64.ShellN
import Mathri.Exp2.F64.P1.Spec
import Mathri.F64.Scale
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Pow.F64.Ln

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2 (L64Words L64Inst l64OrdOK)
open Mathri.Exp2 (E64Words E64Inst P0FastInst wP1 p1_cond)

/-- **The core** with the fast path: on `pq64FastNCRW` and `|th| < 1012` the word of `pfE` on
`y = n`, otherwise the core of `pown_p0` with FMA. -/
def pfnMagW (L : L64Words) (E : E64Words) (T : List (BitVec 64)) (ax n : BitVec 64) : BitVec 64 :=
  if pq64FastNCRW ax n then
    let t := pfT L (ofW64 ax) (cvt64F n)
    if pfThOK t.1 then word64 (pfE T t.1 t.2) else pnMagW false L E ax n
  else pnMagW false L E ax n

/-- The core as a program on `[n, ax]`, the core of `pown_p0` called as `slow`. -/
def pfnMagWIR (L : L64Words) (E : E64Words) (T : List (BitVec 64)) (slow : String) :
    Exp [.u64, .u64] .u64 :=
  .ite (pq64FastNCRIR (v# 1) (v# 0))
    -- y: [y, n, ax]; x: [x, y, n, ax]
    (.let_ (.cvt64 (v# 0))
    (.let_ (.ofBits64 (v# 2))
    (.unpack (pfTIR L)
    -- [tl, th, x, y, n, ax]
    (.ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word wP1))
      (.bits64 (.let_ (v# 1) (pfEIR T)))
      (pnCallIR false slow L E (v# 5) (v# 4))))))
    (pnCallIR false slow L E (v# 1) (v# 0))

/-- The call of the core on `(ax, n)`, as the C function `name`. -/
def pfnCallIR (name slow : String) (L : L64Words) (E : E64Words) (T : List (BitVec 64)) {Γ : List Ty}
    (ax : Exp Γ .u64) (n : Exp Γ .u64) : Exp Γ .u64 :=
  .call (ps := [.u64, .u64]) name .hot (pfnMagWIR L E T slow) (.tcons ax (.tcons n .tnil))

/-- **`pown_p0` with FMA**: the fast path straight on `pq64FastNCRW` and `|th| < 1012`, otherwise a
cold call of the shell `slowBody` (around `pfnMagW`). -/
def pfnFastIR (L : L64Words) (T : List (BitVec 64)) (slowName : String)
    (slowBody : Exp [.u64, .f64] .f64) : Exp [.u64, .f64] .f64 :=
  .ite (pq64FastNCRIR (.bits64 (v# 1)) (v# 0))
    -- [n, x]; y: [y, n, x]; [x, y, n, x]
    (.let_ (.cvt64 (v# 0))
    (.let_ (v# 2)
    (.unpack (pfTIR L)
    -- [tl, th, x, y, n, x]
    (.ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word wP1))
      (.let_ (v# 1) (pfEIR T))
      (.call (ps := [.f64, .u64]) slowName .cold slowBody (.tcons (v# 5) (.tcons (v# 4) .tnil)))))))
    (.call (ps := [.f64, .u64]) slowName .cold slowBody (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-! ## The core -/

private theorem bv64_or_eq_zero {a b : BitVec 64} (h : (a ||| b) = 0#64) : a = 0#64 ∧ b = 0#64 := by
  constructor <;> (ext i; have hi := congrArg (fun v => v[i]) h; simp only [BitVec.getElem_or,
    BitVec.getElem_zero, Bool.or_eq_false_iff] at hi; simp [hi])

private theorem fastN_spec {ux n : BitVec 64} (h : pq64FastNCRW ux n = true) :
    0x0010000000000000 ≤ ux.toNat ∧ ux.toNat < 0x7ff0000000000000 ∧ pncSmall n = true ∧
      n ≠ 0#64 := by
  unfold pq64FastNCRW at h
  rw [decide_eq_true_iff] at h
  obtain ⟨h123, h4⟩ := bv64_or_eq_zero h
  obtain ⟨h12, -⟩ := bv64_or_eq_zero h123
  obtain ⟨h1, h2⟩ := bv64_or_eq_zero h12
  have hx : (ux - 0x0010000000000000#64).toNat < (0x7fe0000000000000#64).toNat := by
    by_contra hc; simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at h1
    exact absurd h1 (by decide)
  have hn : pncSmall n = true := by
    unfold pncSmall; rw [decide_eq_true_iff]
    by_contra hc; simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at h2
    exact absurd h2 (by decide)
  have hne0 : n ≠ 0#64 := by intro heq; simp [heq] at h4
  have hu := ux.isLt
  rw [BitVec.toNat_sub] at hx
  simp only [show (0x0010000000000000#64).toNat = 0x0010000000000000 from rfl,
    show (0x7fe0000000000000#64).toNat = 0x7fe0000000000000 from rfl] at hx
  refine ⟨?_, ?_, hn, hne0⟩ <;> omega

set_option maxRecDepth 100000 in
/-- **The core's word**: below `2^63` and within an ulp of `|x|^n`. -/
theorem pfnMagW_p0 {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hord : l64OrdOK L.R L.Lh L.Ll = true)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4)
    {W : E64Words} {T : List (BitVec 64)} {d1 d2 d3 d4 : ℚ} (hT : P0FastInst W T d1 d2 d3 d4)
    {ax : BitVec 64} (n : BitVec 64) (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) :
    (pfnMagW L E T ax n).toNat < 2 ^ 63 ∧
      Close64 (ofW64 (pfnMagW L E T ax n)) (val (ofW64 ax) ^ n.toInt) 0 := by
  unfold pfnMagW
  by_cases hf : pq64FastNCRW ax n = true
  · simp only [hf, ↓reduceIte]
    by_cases ht : pfThOK (pfT L (ofW64 ax) (cvt64F n)).1 = true
    · simp only [ht, ↓reduceIte]
      obtain ⟨hx1, hx2, hs, -⟩ := fastN_spec hf
      obtain ⟨fth, hth⟩ := p1_cond (x := (pfT L (ofW64 ax) (cvt64F n)).1) (by
        unfold pfThOK at ht; rw [decide_eq_true_iff] at ht; exact ht)
      have hxw : ExecFloat.Binary.toNatBits (ofW64 ax) = ax.toNat := toNatBits_ofW64 ax
      have hax63 : ax.toNat < 2 ^ 63 := by omega
      have hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ val (ofW64 ax) := by
        have e : wordAbs 0x0010000000000000 = 2 ^ (-1022 : ℤ) := by
          unfold wordAbs; norm_num
          rw [show (2 : ℝ) ^ 1074 = 4503599627370496 * 2 ^ 1022 by
            rw [show (1074 : ℕ) = 52 + 1022 from rfl, pow_add]; norm_num]; field_simp
        obtain ⟨-, w2, w3⟩ := word_cmp hx (c := 0x0010000000000000) (by norm_num)
        rw [hxw, Nat.mod_eq_of_lt hax63, e, abs_of_pos hpos] at w2 w3
        rcases Nat.lt_or_eq_of_le hx1 with h | h
        · exact (w3 h).le
        · exact (w2 h.symm).ge
      have hle : |n.toInt| ≤ 2 ^ 53 := (pncSmall_iff n).1 hs
      obtain ⟨fy, vy⟩ := cvt64_small hle
      have hy : |val (cvt64F n)| ≤ 2 ^ 64 := by
        rw [vy]
        have : ((|n.toInt| : ℤ) : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hle
        rw [← Int.cast_abs]; linarith only [this]
      obtain ⟨-, ftl, hX, htl⟩ := pfT_spec hL.tab hord hx hlo fy hy hth.le
      obtain ⟨fE, Epos, hE⟩ := pfE_spec hT fth hth ftl htl hX
      have hw : (word64 (pfE T (pfT L (ofW64 ax) (cvt64F n)).1
          (pfT L (ofW64 ax) (cvt64F n)).2)).toNat < 2 ^ 63 := by
        rw [ux_toNatD]
        by_contra h
        have := (val_word_sign _ fE).2.1 (by omega)
        linarith only [this, Epos]
      refine ⟨hw, Or.inl ⟨?_, ?_⟩⟩
      · rw [ofW64_word64]; exact fE
      · rw [ofW64_word64, zpow_zero, one_mul, ← Real.rpow_intCast, ← vy, pd_rpow hpos]; exact hE
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      exact pnMagW_p0 hL hE n hx hpos
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]
    exact pnMagW_p0 hL hE n hx hpos

/-- **`pown` within an ulp** on the fast core, with no axiom. -/
theorem pown_p0f {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hord : l64OrdOK L.R L.Lh L.Ll = true)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4)
    {W : E64Words} {T : List (BitVec 64)} {d1 d2 d3 d4 : ℚ} (hT : P0FastInst W T d1 d2 d3 d4) :
    PownSpec64 (pownG (pfnMagW L E T)) 0 := by
  refine ⟨fun x n hxf hx0 => ?_, pownG_ends _⟩
  refine (pownG_dom _ (fun z r => r ≠ 0 ∧ Close64 z r 0) ⟨one_ne_zero, close64_one⟩
    (fun m r hm h => ⟨neg_ne_zero.2 h.1, close64_neg hm h.1 h.2⟩)
    (fun _ ax h1 h2 => ?_) hxf hx0).2
  obtain ⟨hm, hc⟩ := pfnMagW_p0 hL hord hE hT n h1 h2
  exact ⟨hm, (zpow_pos h2 _).ne', hc⟩

/-! ## The programs -/

set_option maxRecDepth 100000 in
private theorem pfTIR_eval (W : L64Words) {Γ : List Ty} (x y : Binary64) (ρ : Env Γ) :
    (pfTIR W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x (.cons y ρ)) =
      ((pfT W x y).1, (pfT W x y).2, ()) := by
  simp only [pfTIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, pfLnIR_eval]
  rfl

set_option maxRecDepth 100000 in
private theorem pfEIR_eval (T : List (BitVec 64)) {Γ : List Ty} (th tl : Binary64) (ρ : Env Γ) :
    (pfEIR T).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons th (.cons tl ρ)) =
      pfE T th tl := by
  simp only [pfEIR, Exp.evalP, Env.get]
  rfl

private theorem pnCall_ok' (slow : String) (L : L64Words) (E : E64Words) {Γ' : List Ty}
    (a : Exp Γ' .u64) (b : Exp Γ' .u64) (ρ : Env Γ') :
    (pnCallIR false slow L E a b).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      pnMagW false L E (a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (b.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) :=
  pnCallIR_ok (nf := false) slow L E a b ρ

set_option maxRecDepth 100000 in
private theorem pfnMagWIR_eval (L : L64Words) (E : E64Words) (T : List (BitVec 64)) (slow : String)
    (ax n : BitVec 64) :
    (pfnMagWIR L E T slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons ax .nil)) =
      pfnMagW L E T ax n := by
  simp only [pfnMagWIR, pq64FastNCRIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, pfTIR_eval,
    pfEIR_eval, pnCall_ok']
  rfl

theorem pfnCallIR_ok (name slow : String) (L : L64Words) (E : E64Words) (T : List (BitVec 64)) :
    PnMagOK (fun ax n => pfnCallIR name slow L E T ax n) (pfnMagW L E T) := by
  intro Γ' ax n ρ
  unfold pfnCallIR
  rw [show ∀ (B : Exp [.u64, .u64] .u64),
      (Exp.call (ps := [.u64, .u64]) name .hot B (.tcons ax (.tcons n .tnil))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      B.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (n.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (.cons (ax.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) .nil)) from fun _ => rfl,
    pfnMagWIR_eval]

private theorem ax_eq_ux {x : Binary64} (hpos : (word64 x).toNat < 2 ^ 63) :
    (word64 x &&& 0x7fffffffffffffff#64) = word64 x := by
  apply BitVec.eq_of_toNat_eq
  rw [ax_toNatD, ux_toNatD] at *
  exact Nat.mod_eq_of_lt hpos

private theorem pownG_on_fast {magF : BitVec 64 → BitVec 64 → BitVec 64} {x : Binary64}
    {n : BitVec 64} (hx1 : 1 ≤ (word64 x).toNat) (hx2 : (word64 x).toNat < 0x7ff0000000000000)
    (hne0 : n ≠ 0#64) :
    pownG magF x n = ofW64 (magF (word64 x) n) := by
  have hax : (word64 x &&& 0x7fffffffffffffff#64) = word64 x := ax_eq_ux (by omega)
  have hsx : (word64 x &&& 0x8000000000000000#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [sx_toNatD, ite_eq_left (show ExecFloat.Binary.toNatBits x < 2 ^ 63 by rw [← ux_toNatD]; omega)]
    rfl
  unfold pownG
  simp only [hax, hsx, hne0,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (word64 x).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show word64 x ≠ 0x7ff0000000000000#64 from fun e => by
      have := congrArg BitVec.toNat e
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this; omega,
    decide_false, Bool.false_eq_true, ite_false, ite_self, BitVec.or_zero]

set_option maxRecDepth 100000 in
private theorem pfnFastIR_eq (L : L64Words) (E : E64Words) (T : List (BitVec 64)) (slowName : String)
    {slowBody : Exp [.u64, .f64] .f64}
    (hslow : ∀ x n, pq64FastNCRW (word64 x) n = true →
      slowBody.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
        ofW64 (pfnMagW L E T (word64 x) n))
    (x : Binary64) (n : BitVec 64) :
    (pfnFastIR L T slowName slowBody).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons n (.cons x .nil)) =
      slowBody.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) := by
  unfold pfnFastIR
  simp only [pq64FastNCRIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, pfTIR_eval, pfEIR_eval]
  change (if pq64FastNCRW (word64 x) n then _ else
    slowBody.evalP _ (.cons n (.cons x .nil))) = _
  by_cases hf : pq64FastNCRW (word64 x) n = true
  · simp only [hf, ↓reduceIte]
    split_ifs with hth
    · rw [hslow x n hf]
      unfold pfnMagW pfThOK
      simp only [hf, ↓reduceIte, ofW64_word64]
      split_ifs with h2
      · exact (ofW64_word64 _).symm
      · exact absurd (decide_eq_true hth) h2
    · rfl
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]

theorem pfnFast_eval (L : L64Words) (E : E64Words) (T : List (BitVec 64)) (slowName name slow : String)
    (x : Binary64) (n : BitVec 64) :
    (pfnFastIR L T slowName (pownIR (pfnCallIR name slow L E T))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      pownG (pfnMagW L E T) x n := by
  rw [pfnFastIR_eq L E T slowName (fun x n hf => by
      obtain ⟨hx1, hx2, -, hne0⟩ := fastN_spec hf
      rw [pownIR_eval (pfnCallIR_ok name slow L E T), pownG_on_fast (by omega) hx2 hne0]),
    pownIR_eval (pfnCallIR_ok name slow L E T)]

theorem pfnFast_run (L : L64Words) (E : E64Words) (T : List (BitVec 64))
    (slowName name slow fn : String) :
    (⟨fn, pfnFastIR L T slowName (pownIR (pfnCallIR name slow L E T))⟩ : Fn2ND).run =
      pownG (pfnMagW L E T) :=
  funext fun x => funext fun n => pfnFast_eval L E T slowName name slow x n

end Mathri.Pow.F64.Ln
