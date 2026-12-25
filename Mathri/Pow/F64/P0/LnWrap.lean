/-
**`pow_p0` and `powr_p0` with FMA on the natural-logarithm fast path.**

The core `pfMagW` runs `pfT` and `pfE` on `pq64FastW` (positive normal `x ≠ 1`, `2^-70 ≤ |y| < 2^64`)
and `|th| < 1012`, and the core of `pow_p0` (`pdMagW false`) otherwise. `pfFastIR` inlines the fast
path and calls a shell around `pfMagW` (`powIR`, `powrIR`) for everything else.

* `pfMagW_p0`: the core's word is positive and within an ulp of `|x|^y`;
* `pow_p0f`, `powr_p0f`: `PowSpec64`, `PowrSpec64` at `p = 0`, with no axiom;
* `pfFast_eval`, `powrPfFast_eval`: the programs compute `powG pfMagW`, `powrG pfMagW`.
-/
module

public import Mathri.Pow.F64.P0.LnFn
public import Mathri.Pow.F64.FastWrap
public import Mathri.Pow.F64.P0.Spec
public import Mathri.Exp2.F64.P0.Kernel
import Mathri.Pow.F64.P0.LnT
import Mathri.Pow.F64.P0.LnExp
import Mathri.Pow.F64.Core
import Mathri.Exp2.F64.P1.Spec
import Mathri.F64.Sign
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.Pow.F64.Shell

@[expose] public section

namespace Mathri.Pow.F64.Ln

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2 (L64Words L64Inst l64OrdOK)
open Mathri.Exp2 (E64Words E64Inst P0FastInst wP1 p1_cond)

/-- The fast path's test on `th`: `|th| < 1012`. -/
def pfThOK (th : Binary64) : Bool := decide ((word64 th &&& 0x7fffffffffffffff#64).toNat < wP1.toNat)

/-- **The core** with the fast path: on `pq64FastW` and `|th| < 1012` the word of `pfE`, otherwise
the core of `pow_p0` with FMA. -/
def pfMagW (L : L64Words) (E : E64Words) (T : List (BitVec 64)) (ax : BitVec 64) (y : Binary64) :
    BitVec 64 :=
  if pq64FastW ax (word64 y &&& 0x7fffffffffffffff#64) then
    let t := pfT L (ofW64 ax) y
    if pfThOK t.1 then word64 (pfE T t.1 t.2) else pdMagW false L E ax y
  else pdMagW false L E ax y


/-- The core as a program on `[y, ax]` (as `pdMagWIR`), the core of `pow_p0` called as `slow`. -/
def pfMagWIR (L : L64Words) (E : E64Words) (T : List (BitVec 64)) (slow : String) :
    Exp [.f64, .u64] .u64 :=
  .note (.rem "|x|^y as a binary64 word, ax = bits of |x|.") <|
  .note (.rem "Fast path (normal x != 1, 2^-70 <= |y| < 2^64): y*log2(x) = th + tl in") <|
  .note (.rem "double-double, then 2^(th + tl).") <|
  .ite (pq64FastIR (v# 1) (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
    -- [x, y, ax]
    (.let_ "x" (.ofBits64 (v# 1))
    (.unpack (names := ["th", "tl"]) (pfTIR L)
    -- [tl, th, x, y, ax]
    (.note (.rem "2^(th + tl) if |th| < 1012, else the general core (cold call)")
    (.ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word wP1))
      (.bits64 (.let_ "" (v# 1) (pfEIR T)))
      (pdCallIR false slow L E (v# 4) (v# 3))))))
    (.note (.rem "Outside the fast path: the general core")
      (pdCallIR false slow L E (v# 1) (v# 0)))

/-- The call of the core on `(ax, y)`, as the C function `name`. -/
def pfCallIR (name slow : String) (L : L64Words) (E : E64Words) (T : List (BitVec 64)) {Γ : List Ty}
    (ax : Exp Γ .u64) (y : Exp Γ .f64) : Exp Γ .u64 :=
  .call (ps := [.u64, .f64]) (params := ["ax", "y"]) name .hot (pfMagWIR L E T slow) (.tcons ax
    (.tcons y .tnil))

/-- **`pow_p0` and `powr_p0` with FMA**: the fast path straight on `pq64FastW` and `|th| < 1012`,
otherwise a cold call of the shell `slowBody` (around `pfMagW`). -/
def pfFastIR (L : L64Words) (T : List (BitVec 64)) (slowName : String)
    (slowBody : Exp [.f64, .f64] .f64) : Exp [.f64, .f64] .f64 :=
  .note (.rem "Fast path inlined: x^y = 2^(y*log2(x)), y*log2(x) = th + tl in") <|
  .note (.rem "double-double,") <|
  .note (.rem "for normal x > 0, x != 1, 2^-70 <= |y| < 2^64. All other inputs take the") <|
  .note (.rem "slow function.") <|
  .ite (pq64FastIR (.bits64 (v# 1)) (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
    -- [y, x]; [x, y, x]
    (.let_ "" (v# 1)
    (.unpack (names := ["th", "tl"]) (pfTIR L)
    -- [tl, th, x, y, x]
    (.note (.rem "2^(th + tl) if |th| < 1012, away from overflow and underflow")
    (.ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word wP1))
      (.let_ "" (v# 1) (pfEIR T))
      (.call (ps := [.f64, .f64]) (params := ["x", "y"]) slowName .cold slowBody (.tcons (v# 4)
        (.tcons (v# 3) .tnil)))))))
    (.note (.rem "Special and rare inputs")
    (.call (ps := [.f64, .f64]) (params := ["x", "y"]) slowName .cold slowBody (.tcons (v# 1)
      (.tcons (v# 0) .tnil))))


/-! ## The core -/

set_option maxRecDepth 100000 in
/-- **The core's word**: below `2^63` and within an ulp of `|x|^y`. -/
theorem pfMagW_p0 {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hord : l64OrdOK L.R L.Lh L.Ll = true)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4)
    {W : E64Words} {T : List (BitVec 64)} {d1 d2 d3 d4 : ℚ} (hT : P0FastInst W T d1 d2 d3 d4)
    {ax : BitVec 64} {y : Binary64}
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y) :
    (pfMagW L E T ax y).toNat < 2 ^ 63 ∧
      Close64 (ofW64 (pfMagW L E T ax y)) (val (ofW64 ax) ^ val y) 0 := by
  unfold pfMagW
  by_cases hf : pq64FastW ax (word64 y &&& 0x7fffffffffffffff#64) = true
  · simp only [hf, ↓reduceIte]
    by_cases ht : pfThOK (pfT L (ofW64 ax) y).1 = true
    · simp only [ht, ↓reduceIte]
      obtain ⟨hx1, hx2, -, hy1, hy2⟩ := pq64FastW_spec hf
      obtain ⟨fth, hth⟩ := p1_cond (x := (pfT L (ofW64 ax) y).1) (by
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
      have hy : |val y| ≤ 2 ^ 64 := by
        rw [ax_toNatD] at hy2
        have h1 := (word_cmp fy (c := 0x43f0000000000000) (by norm_num)).1 hy2
        have h2 : wordAbs 0x43f0000000000000 = 2 ^ 64 := by unfold wordAbs; norm_num
        rw [h2] at h1; exact h1.le
      obtain ⟨-, ftl, hX, htl⟩ := pfT_spec hL.tab hord hx hlo fy hy hth.le
      obtain ⟨fE, Epos, hE⟩ := pfE_spec hT fth hth ftl htl hX
      have hw : (word64 (pfE T (pfT L (ofW64 ax) y).1 (pfT L (ofW64 ax) y).2)).toNat < 2 ^ 63 := by
        rw [ux_toNatD]
        by_contra h
        have := (val_word_sign _ fE).2.1 (by omega)
        linarith only [this, Epos]
      refine ⟨hw, Or.inl ⟨?_, ?_⟩⟩
      · rw [ofW64_word64]; exact fE
      · rw [ofW64_word64, zpow_zero, one_mul, pd_rpow hpos]; exact hE
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      exact pdMagW_p0 hL hE hx hpos fy
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]
    exact pdMagW_p0 hL hE hx hpos fy

/-! ## The functions -/

/-- **`pow` within an ulp** on the fast core, with no axiom. -/
theorem pow_p0f {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hord : l64OrdOK L.R L.Lh L.Ll = true)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4)
    {W : E64Words} {T : List (BitVec 64)} {d1 d2 d3 d4 : ℚ} (hT : P0FastInst W T d1 d2 d3 d4) :
    PowSpec64 (powG (pfMagW L E T)) 0 := by
  refine ⟨fun x y hd => ?_, powG_endsD _⟩
  refine (powG_domD _ (fun z r => r ≠ 0 ∧ Close64 z r 0) ⟨one_ne_zero, close64_one⟩
    (fun m r hm h => ⟨neg_ne_zero.2 h.1, close64_neg hm h.1 h.2⟩)
    (fun ax y h1 h2 h3 _ => ?_) hd).2
  obtain ⟨hm, hc⟩ := pfMagW_p0 hL hord hE hT h1 h2 h3
  exact ⟨hm, (Real.rpow_pos_of_pos h2 _).ne', hc⟩

/-- **`powr` within an ulp** on the fast core, with no axiom. -/
theorem powr_p0f {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hord : l64OrdOK L.R L.Lh L.Ll = true)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4)
    {W : E64Words} {T : List (BitVec 64)} {d1 d2 d3 d4 : ℚ} (hT : P0FastInst W T d1 d2 d3 d4) :
    PowrSpec64 (powrG (pfMagW L E T)) 0 :=
  ⟨fun _ _ hd => powrG_domD _ (fun z r => Close64 z r 0) close64_one
    (fun _ _ h1 h2 h3 _ => (pfMagW_p0 hL hord hE hT h1 h2 h3).2) hd, powrG_endsD _⟩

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

private theorem pdCall_ok' (slow : String) (L : L64Words) (E : E64Words) {Γ' : List Ty}
    (a : Exp Γ' .u64) (b : Exp Γ' .f64) (ρ : Env Γ') :
    (pdCallIR false slow L E a b).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      pdMagW false L E (a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (b.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) :=
  pdCallIR_ok (nf := false) slow L E a b ρ

set_option maxRecDepth 100000 in
private theorem pfMagWIR_eval (L : L64Words) (E : E64Words) (T : List (BitVec 64)) (slow : String)
    (ax : BitVec 64) (y : Binary64) :
    (pfMagWIR L E T slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons ax .nil)) =
      pfMagW L E T ax y := by
  simp only [pfMagWIR, pq64FastIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, pfTIR_eval,
    pfEIR_eval, pdCall_ok']
  rfl

theorem pfCallIR_ok (name slow : String) (L : L64Words) (E : E64Words) (T : List (BitVec 64)) :
    PdMagOK (fun ax y => pfCallIR name slow L E T ax y) (pfMagW L E T) := by
  intro Γ' ax y ρ
  unfold pfCallIR
  rw [pdCall_eval, pfMagWIR_eval]

set_option maxRecDepth 100000 in
private theorem pfFastIR_eq (L : L64Words) (E : E64Words) (T : List (BitVec 64)) (slowName : String)
    {slowBody : Exp [.f64, .f64] .f64}
    (hslow : ∀ x y, pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true →
      slowBody.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
        ofW64 (pfMagW L E T (word64 x) y))
    (x y : Binary64) :
    (pfFastIR L T slowName slowBody).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons y (.cons x .nil)) =
      slowBody.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
  unfold pfFastIR
  simp only [pq64FastIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, pfTIR_eval, pfEIR_eval]
  change (if pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) then _ else
    slowBody.evalP _ (.cons y (.cons x .nil))) = _
  by_cases hf : pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true
  · simp only [hf, ↓reduceIte]
    split_ifs with hth
    · rw [hslow x y hf]
      unfold pfMagW pfThOK
      simp only [hf, ↓reduceIte, ofW64_word64]
      split_ifs with h2
      · exact (ofW64_word64 _).symm
      · exact absurd (decide_eq_true hth) h2
    · rfl
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]

theorem pfFast_eval (L : L64Words) (E : E64Words) (T : List (BitVec 64)) (slowName name slow : String)
    (x y : Binary64) :
    (pfFastIR L T slowName (powIR (pfCallIR name slow L E T))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      powG (pfMagW L E T) x y := by
  rw [pfFastIR_eq L E T slowName (fun x y hf => by
      rw [powIR_eval (pfCallIR_ok name slow L E T), powG_on_fast hf]),
    powIR_eval (pfCallIR_ok name slow L E T)]

theorem powrPfFast_eval (L : L64Words) (E : E64Words) (T : List (BitVec 64))
    (slowName name slow : String) (x y : Binary64) :
    (pfFastIR L T slowName (powrIR (pfCallIR name slow L E T))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      powrG (pfMagW L E T) x y := by
  rw [pfFastIR_eq L E T slowName (fun x y hf => by
      rw [powrIR_eval (pfCallIR_ok name slow L E T), powrG_on_fast hf]),
    powrIR_eval (pfCallIR_ok name slow L E T)]

theorem pfFast_run (L : L64Words) (E : E64Words) (T : List (BitVec 64)) (slowName name slow fn : String) :
    (⟨fn, pfFastIR L T slowName (powIR (pfCallIR name slow L E T))⟩ : Fn2D).run =
      powG (pfMagW L E T) :=
  funext fun x => funext fun y => pfFast_eval L E T slowName name slow x y

theorem powrPfFast_run (L : L64Words) (E : E64Words) (T : List (BitVec 64))
    (slowName name slow fn : String) :
    (⟨fn, pfFastIR L T slowName (powrIR (pfCallIR name slow L E T))⟩ : Fn2D).run =
      powrG (pfMagW L E T) :=
  funext fun x => funext fun y => powrPfFast_eval L E T slowName name slow x y

end Mathri.Pow.F64.Ln
