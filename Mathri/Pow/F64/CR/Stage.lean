/-
**A stage of the correctly rounded binary64 powers**: a program without a table-maker's dilemma of its
own that returns a value and a flag, `0` where the value is proved to be `RN(x^y)` (`Stage`).

`stageIR` runs it on `pq64FastW` (positive normal `x ≠ 1`, `2^-70 ≤ |y| < 2^64`) and calls a
correctly rounded program `slowBody`, cold, everywhere else and where the flag is not `0`.
`stageNIR` does the same for `pown`, with `y = n` as a binary64, on `0 < |n| ≤ 2^53`.

`Stage.pow`, `Stage.powr`, `Stage.pown`: the certified functions around one for `slowBody`, which may
itself be a stage. The special values are those of `slowBody`, which a stage never meets.
-/
module

public import Mathri.Pow.F64.CR.LnWrap
public import Mathri.Pow.F64.CR.LnWrapN
import Mathri.Pow.F64.CR.SpecN
import Mathri.Pow.F64.Shell
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Pow.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A program on `[x, y, …]` that gives a value and a flag, and what the flag `0` promises. -/
structure Stage where
  ir : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .u64])
  run : Binary64 → Binary64 → Binary64 × BitVec 64
  eval : ∀ {Γ : List Ty} (x y : Binary64) (ρ : Env Γ),
    (ir (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x (.cons y ρ)) =
      ((run x y).1, (run x y).2, ())
  noFail : ∀ {Γ : List Ty}, (ir (Γ := Γ)).hasFail = false
  sound : ∀ x y : Binary64, Fin64 x → (2 : ℝ) ^ (-1022 : ℤ) ≤ val x → val x ≠ 1 → Fin64 y →
    1 / 2 ^ 70 ≤ |val y| → |val y| ≤ 2 ^ 64 → (run x y).2 = 0#64 →
      |powR (val x) (val y)| < ovf64 ∧ Fin64 (run x y).1 ∧
        val (run x y).1 = Model.roundAt fmt (powR (val x) (val y))

namespace Stage

variable (S : Stage)

/-- The stage in front of `slowBody`. -/
def stageIR (slowName : String) (slowBody : Exp [.f64, .f64] .f64) : Exp [.f64, .f64] .f64 :=
  .note (.rem "Fast stage for normal x > 0, x != 1 and 2^-70 <=") <|
  .note (.rem "|y| < 2^64; the slow function elsewhere") <|
  .ite (pq64FastIR (.bits64 (v# 1)) (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
    -- [y, x]; [x, y, x]
    (.let_ "" (v# 1)
    (.unpack (names := ["value", "flag"]) S.ir
    -- [flag, value, x, y, x]
    (.note (.rem "flag = 0: the stage proved its value correctly rounded") <|
     .ite (.eq (v# 0) (.word 0#64)) (v# 1)
      (.call (ps := [.f64, .f64]) (params := ["x", "y"]) slowName .cold slowBody
        (.tcons (v# 2) (.tcons (v# 3) .tnil))))))
    (.call (ps := [.f64, .f64]) (params := ["x", "y"]) slowName .cold slowBody
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-- What `stageIR` computes around `slow`, and whether it fails. -/
def stageRun {α : Type} (fast : Binary64 → α) (slow : Binary64 → Binary64 → α) (x y : Binary64) : α :=
  if pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) then
    if decide ((S.run x y).2 = 0#64) then fast (S.run x y).1 else slow x y
  else slow x y

/-- `stageIR` for `pown`, on `[n, x]`. -/
def stageNIR (slowName : String) (slowBody : Exp [.u64, .f64] .f64) : Exp [.u64, .f64] .f64 :=
  .note (.rem "Fast stage for normal x > 0, x != 1 and 0 < |n| <= 2^53, with y = n exact;") <|
  .note (.rem "the slow function elsewhere") <|
  .ite (pq64FastNCRIR (.bits64 (v# 1)) (v# 0))
    -- [n, x]; [y, n, x]; [x, y, n, x]
    (.let_ "y" (.cvt64 (v# 0))
    (.let_ "" (v# 2)
    (.unpack (names := ["value", "flag"]) S.ir
    -- [flag, value, x, y, n, x]
    (.note (.rem "flag = 0: the stage proved its value correctly rounded") <|
     .ite (.eq (v# 0) (.word 0#64)) (v# 1)
      (.call (ps := [.f64, .u64]) (params := ["x", "n"]) slowName .cold slowBody
        (.tcons (v# 2) (.tcons (v# 4) .tnil)))))))
    (.call (ps := [.f64, .u64]) (params := ["x", "n"]) slowName .cold slowBody
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

def stageNRun {α : Type} (fast : Binary64 → α) (slow : Binary64 → BitVec 64 → α) (x : Binary64)
    (n : BitVec 64) : α :=
  if pq64FastNCRW (word64 x) n then
    if decide ((S.run x (cvt64F n)).2 = 0#64) then fast (S.run x (cvt64F n)).1 else slow x n
  else slow x n

/-! ## The programs -/

set_option maxRecDepth 100000 in
theorem stageIR_eval (slowName : String) (slowBody : Exp [.f64, .f64] .f64) (x y : Binary64) :
    (S.stageIR slowName slowBody).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons y (.cons x .nil)) =
      S.stageRun id (fun x y => slowBody.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons y (.cons x .nil))) x y := by
  simp only [stageIR, stageRun, pq64FastIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, S.eval]
  rfl

set_option maxRecDepth 100000 in
theorem stageIR_fails (slowName : String) (slowBody : Exp [.f64, .f64] .f64) (x y : Binary64) :
    (S.stageIR slowName slowBody).failsP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons y (.cons x .nil)) =
      S.stageRun (fun _ => false) (fun x y => slowBody.failsP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons y (.cons x .nil))) x y := by
  have h1 : ∀ ρ : Env [.f64, .f64, .f64],
      (S.ir (Γ := [.f64])).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false :=
    Exp.failsP_of_hasFail _ _ S.noFail
  simp only [stageIR, stageRun, pq64FastIR, Exp.failsP, Exp.evalP, Env.get, Env.pushT,
    List.reverseAux, S.eval, h1, Bool.false_or, Bool.or_false, ite_self]
  rfl

set_option maxRecDepth 100000 in
theorem stageNIR_eval (slowName : String) (slowBody : Exp [.u64, .f64] .f64) (x : Binary64)
    (n : BitVec 64) :
    (S.stageNIR slowName slowBody).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons n (.cons x .nil)) =
      S.stageNRun id (fun x n => slowBody.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons n (.cons x .nil))) x n := by
  simp only [stageNIR, stageNRun, pq64FastNCRIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    S.eval]
  rfl

set_option maxRecDepth 100000 in
theorem stageNIR_fails (slowName : String) (slowBody : Exp [.u64, .f64] .f64) (x : Binary64)
    (n : BitVec 64) :
    (S.stageNIR slowName slowBody).failsP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons n (.cons x .nil)) =
      S.stageNRun (fun _ => false) (fun x n => slowBody.failsP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil))) x n := by
  have h1 : ∀ ρ : Env [.f64, .f64, .u64, .f64],
      (S.ir (Γ := [.u64, .f64])).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false :=
    Exp.failsP_of_hasFail _ _ S.noFail
  simp only [stageNIR, stageNRun, pq64FastNCRIR, Exp.failsP, Exp.evalP, Env.get, Env.pushT,
    List.reverseAux, S.eval, h1, Bool.false_or, Bool.or_false, ite_self]
  rfl

/-! ## `pow` and `powr` -/

private theorem ne_one {x : Binary64} (fx : Fin64 x) (hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x)
    (h : ExecFloat.Binary.toNatBits x ≠ 0x3ff0000000000000) : val x ≠ 1 := by
  intro h1
  obtain ⟨a, b, -⟩ := pos_word fx hlo
  obtain ⟨w1, w2, w3⟩ := word_cmp fx (c := 0x3ff0000000000000) (by norm_num)
  have e : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
  rw [Nat.mod_eq_of_lt a, h1, abs_one, e] at w1 w3
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits x) 0x3ff0000000000000 with g | g | g
  · exact lt_irrefl _ (w1 g)
  · exact h g
  · exact lt_irrefl _ (w3 g)

theorem fast {x y : Binary64}
    (hf : pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true)
    (h : (S.run x y).2 = 0#64) : RN64 (S.run x y).1 (powR (val x) (val y)) := by
  obtain ⟨-, -, hne, fy, -⟩ := LnCR.pz_fdom hf
  obtain ⟨hx1, hx2, -, hy1, hy2⟩ := pq64FastW_spec hf
  obtain ⟨fx, -, hlo⟩ := LnCR.pz_x hx1 hx2
  rw [ax_toNatD] at hy1 hy2
  have yl : 1 / 2 ^ 70 ≤ |val y| := by
    have e : wordAbs 0x3b90000000000000 = 1 / 2 ^ 70 := by unfold wordAbs; norm_num
    rw [← e]
    obtain ⟨-, w2, w3⟩ := word_cmp fy (c := 0x3b90000000000000) (by norm_num)
    rcases Nat.lt_or_eq_of_le hy1 with h | h
    · exact (w3 h).le
    · exact (w2 h.symm).ge
  have yu : |val y| ≤ 2 ^ 64 := by
    have e : wordAbs 0x43f0000000000000 = 2 ^ 64 := by unfold wordAbs; norm_num
    rw [← e]; exact ((word_cmp fy (c := 0x43f0000000000000) (by norm_num)).1 hy2).le
  obtain ⟨hov, fz, hz⟩ := S.sound x y fx hlo (ne_one fx hlo hne) fy yl yu h
  exact ⟨fun _ => ⟨fz, hz⟩, fun h => absurd h (not_le.2 hov)⟩

variable {S}

theorem exact {slow : Binary64 → Binary64 → Binary64} {slowF : Binary64 → Binary64 → Bool}
    {x y : Binary64} (hslow : slowF x y = false → RN64 (slow x y) (powR (val x) (val y)))
    (hf : S.stageRun (fun _ => false) slowF x y = false) :
    RN64 (S.stageRun id slow x y) (powR (val x) (val y)) := by
  unfold stageRun at hf ⊢
  split_ifs at hf ⊢ with h1 h2
  · exact S.fast h1 (of_decide_eq_true h2)
  all_goals exact hslow hf

theorem noFails {slowF : Binary64 → Binary64 → Bool} {x y : Binary64} (h : slowF x y = false) :
    S.stageRun (fun _ => false) slowF x y = false := by
  unfold stageRun; split_ifs <;> first | rfl | exact h

/-- Off the fast path, the stage is `slow`. -/
theorem off {slow : Binary64 → Binary64 → Binary64} {x y : Binary64}
    (h : Fin64 x → 0 < val x → ExecFloat.Binary.toNatBits x ≠ 0x3ff0000000000000 → Fin64 y →
      val y ≠ 0 → False) : S.stageRun id slow x y = slow x y := by
  unfold stageRun
  cases hf : pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64)
  · rfl
  · obtain ⟨a, b, c, d, e⟩ := LnCR.pz_fdom hf
    exact (h a b c d e).elim

private theorem one_bits : ExecFloat.Binary.toNatBits
    (ExecFloat.Binary.ofNatBits pw64.one : Binary64) = 0x3ff0000000000000 :=
  toNatBits_ofNatBits_lt _ (by decide)

private theorem fin_ne {x : Binary64} (h : ExecFloat.Binary.isFinite x = false) : ¬ Fin64 x :=
  fun hf => Bool.false_ne_true (h.symm.trans hf)

theorem ends {slow : Binary64 → Binary64 → Binary64} (h : PowEnds64 slow) :
    PowEnds64 (S.stageRun id slow) := by
  dsimp only [PowEnds64, PowEnds, PZero, PInf] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨fun x y hy => ?_, fun y => ?_, fun x y hn hy hx => ?_, fun x y hx hny hy => ?_,
    fun x y hy hfx hx0 => ?_, fun x y hx hny hy => ?_, fun x y hfx hx hfy hy => ?_⟩
  · rw [off fun _ _ _ _ h0 => h0 hy.2]; exact h1 x y hy
  · rw [off fun _ _ h _ _ => h one_bits]; exact h2 y
  · rw [off fun fx _ _ fy _ => hn.elim (fun h => nan_not_fin h fx) (fun h => nan_not_fin h fy)]
    exact h3 x y hn hy hx
  · rw [off fun _ hp _ _ _ => hp.ne' hx.2]; exact h4 x y hx hny hy
  · rw [off fun _ _ _ fy _ => fin_ne hy.1 fy]; exact h5 x y hy hfx hx0
  · rw [off fun fx _ _ _ _ => fin_ne hx.1 fx]; exact h6 x y hx hny hy
  · rw [off fun _ hp _ _ _ => (lt_asymm hp hx)]; exact h7 x y hfx hx hfy hy

theorem endsR {slow : Binary64 → Binary64 → Binary64} (h : PowrEnds64 slow) :
    PowrEnds64 (S.stageRun id slow) := by
  dsimp only [PowrEnds64, PowrEnds, PZero, PInf] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨fun x y hn => ?_, fun x y hny hx => ?_, fun x y hx hy => ?_, fun x y hfx hx hy => ?_,
    fun x y hx hny hy => ?_, fun x y hx hs hny hy => ?_, fun y hy => ?_, fun y hfy => ?_,
    fun x y hy hfx hx hx1 => ?_⟩
  · rw [off fun fx _ _ fy _ => hn.elim (fun h => nan_not_fin h fx) (fun h => nan_not_fin h fy)]
    exact h1 x y hn
  · rw [off fun fx hp _ _ _ => hx.elim (fun h => lt_asymm hp h.2) (fun h => fin_ne h.1.1 fx)]
    exact h2 x y hny hx
  · rw [off fun _ _ _ _ h0 => h0 hy.2]; exact h3 x y hx hy
  · rw [off fun _ _ _ _ h0 => h0 hy.2]; exact h4 x y hfx hx hy
  · rw [off fun _ hp _ _ _ => hp.ne' hx.2]; exact h5 x y hx hny hy
  · rw [off fun fx _ _ _ _ => fin_ne hx.1 fx]; exact h6 x y hx hs hny hy
  · rw [off fun _ _ h _ _ => h one_bits]; exact h7 y hy
  · rw [off fun _ _ h _ _ => h one_bits]; exact h8 y hfy
  · rw [off fun _ _ _ fy _ => fin_ne hy.1 fy]; exact h9 x y hy hfx hx hx1

/-- **`pow_cr` with the stage `S`** in front of a correctly rounded `pow` `C`, the C function
`slowName`. -/
def pow (S : Stage) (slowName thm : String) (C : CertifiedPowCR) : CertifiedPowCR where
  fn := ⟨"mathri_pow_cr", S.stageIR slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have hev : ∀ x y, Fn2D.run ⟨"mathri_pow_cr", S.stageIR slowName C.fn.body⟩ x y =
        S.stageRun id C.fn.run x y := fun x y => S.stageIR_eval slowName C.fn.body x y
    have hfl : ∀ x y, Fn2D.fails ⟨"mathri_pow_cr", S.stageIR slowName C.fn.body⟩ x y =
        S.stageRun (fun _ => false) C.fn.fails x y := fun x y => S.stageIR_fails slowName C.fn.body x y
    refine ⟨fun x y hd hf => ?_, ?_, fun x y hy => ?_⟩
    · rw [hev]; rw [hfl] at hf; exact exact (fun h => C.sound.1 x y hd h) hf
    · rw [show Fn2D.run ⟨"mathri_pow_cr", S.stageIR slowName C.fn.body⟩ = S.stageRun id C.fn.run from
        funext fun x => funext fun y => hev x y]
      exact ends C.sound.2.1
    · rw [hfl]; exact noFails (C.sound.2.2 x y hy)

/-- **`powr_cr` with the stage `S`**. -/
def powr (S : Stage) (slowName thm : String) (C : CertifiedPowrCR) : CertifiedPowrCR where
  fn := ⟨"mathri_powr_cr", S.stageIR slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have hev : ∀ x y, Fn2D.run ⟨"mathri_powr_cr", S.stageIR slowName C.fn.body⟩ x y =
        S.stageRun id C.fn.run x y := fun x y => S.stageIR_eval slowName C.fn.body x y
    have hfl : ∀ x y, Fn2D.fails ⟨"mathri_powr_cr", S.stageIR slowName C.fn.body⟩ x y =
        S.stageRun (fun _ => false) C.fn.fails x y := fun x y => S.stageIR_fails slowName C.fn.body x y
    refine ⟨fun x y hd hf => ?_, ?_, fun x y hy => ?_⟩
    · rw [hev]; rw [hfl] at hf; exact exact (fun h => C.sound.1 x y hd h) hf
    · rw [show Fn2D.run ⟨"mathri_powr_cr", S.stageIR slowName C.fn.body⟩ = S.stageRun id C.fn.run from
        funext fun x => funext fun y => hev x y]
      exact endsR C.sound.2.1
    · rw [hfl]; exact noFails (C.sound.2.2 x y hy)

/-! ## `pown` -/

theorem offN {slow : Binary64 → BitVec 64 → Binary64} {x : Binary64} {n : BitVec 64}
    (h : Fin64 x → 0 < val x → n ≠ 0#64 → False) : S.stageNRun id slow x n = slow x n := by
  unfold stageNRun
  cases hf : pq64FastNCRW (word64 x) n
  · rfl
  · obtain ⟨hx1, hx2, -, -, hn0⟩ := LnCR.fastN_spec hf
    obtain ⟨fx, hpos, -⟩ := LnCR.pz_x hx1 hx2
    exact (h fx hpos hn0).elim

theorem endsN {slow : Binary64 → BitVec 64 → Binary64} (h : PownEnds64 slow) :
    PownEnds64 (S.stageNRun id slow) := by
  dsimp only [PownEnds64, PownEnds, PZero, PInf] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun x => ?_, fun x n hn hn0 => ?_, fun x n hx hn0 => ?_, fun x n hx hn0 => ?_⟩
  · rw [offN (n := 0) fun _ _ h0 => h0 rfl]; exact h1 x
  · rw [offN fun fx _ _ => nan_not_fin hn fx]; exact h2 x n hn hn0
  · rw [offN fun _ hp _ => hp.ne' hx.2]; exact h3 x n hx hn0
  · rw [offN fun fx _ _ => Bool.false_ne_true (hx.1.symm.trans fx)]; exact h4 x n hx hn0

theorem exactN {slow : Binary64 → BitVec 64 → Binary64} {slowF : Binary64 → BitVec 64 → Bool}
    {x : Binary64} {n : BitVec 64} (hslow : slowF x n = false → RN64 (slow x n) (val x ^ n.toInt))
    (hf : S.stageNRun (fun _ => false) slowF x n = false) :
    RN64 (S.stageNRun id slow x n) (val x ^ n.toInt) := by
  unfold stageNRun at hf ⊢
  split_ifs at hf ⊢ with h1 h2
  · obtain ⟨hx1, hx2, hs, hne, hn0⟩ := LnCR.fastN_spec h1
    obtain ⟨fx, -, hlo⟩ := LnCR.pz_x hx1 hx2
    have hle : |n.toInt| ≤ 2 ^ 53 := (pncSmall_iff n).1 hs
    obtain ⟨fy, vy⟩ := cvt64_small hle
    have hn1 : (1 : ℝ) ≤ |(n.toInt : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs fun h => hn0 (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
    have hn2 : |(n.toInt : ℝ)| ≤ 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hle
    have hpw : powR (val x) (val (cvt64F n)) = val x ^ n.toInt := by
      unfold powR; rw [vy, Real.rpow_intCast]
    have hne' : ExecFloat.Binary.toNatBits x ≠ 0x3ff0000000000000 := fun h => hne (by
      show BitVec.ofNat 64 _ = _; rw [h])
    obtain ⟨hov, fz, hz⟩ := S.sound x (cvt64F n) fx hlo (ne_one fx hlo hne') fy
      (by rw [vy]; linarith only [hn1]) (by rw [vy]; linarith only [hn2]) (of_decide_eq_true h2)
    rw [hpw] at hov hz
    exact ⟨fun _ => ⟨fz, hz⟩, fun h => absurd h (not_le.2 hov)⟩
  all_goals exact hslow hf

/-- **`pown_cr` with the stage `S`**. -/
def pown (S : Stage) (slowName thm : String) (C : CertifiedPownCR) : CertifiedPownCR where
  fn := ⟨"mathri_pown_cr", S.stageNIR slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have hev : ∀ x n, Fn2ND.run ⟨"mathri_pown_cr", S.stageNIR slowName C.fn.body⟩ x n =
        S.stageNRun id C.fn.run x n := fun x n => S.stageNIR_eval slowName C.fn.body x n
    have hfl : ∀ x n, Fn2ND.fails ⟨"mathri_pown_cr", S.stageNIR slowName C.fn.body⟩ x n =
        S.stageNRun (fun _ => false) C.fn.fails x n := fun x n => S.stageNIR_fails slowName C.fn.body x n
    refine ⟨fun x n fx hx0 hf => ?_, ?_, fun x n h1 h2 => ?_⟩
    · rw [hev]; rw [hfl] at hf; exact exactN (fun h => C.sound.1 x n fx hx0 h) hf
    · rw [show Fn2ND.run ⟨"mathri_pown_cr", S.stageNIR slowName C.fn.body⟩ =
          S.stageNRun id C.fn.run from funext fun x => funext fun n => hev x n]
      exact endsN C.sound.2.1
    · rw [hfl]; unfold stageNRun; split_ifs <;> first | rfl | exact C.sound.2.2 x n h1 h2

end Stage

end Mathri.Pow.F64
