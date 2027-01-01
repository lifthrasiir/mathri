/-
The binary32 arctangent (`atanf`, and `atanpif` with other tables) by one polynomial for each of
112 cells, with no division (docs/atanf.md, "Rows"), in the caller's rounding mode:

    aw = bits(x) & 0x7fffffff                                    2^-5 ≤ |x| < 4
    t_0 … t_7 = the row i = aw/2^19 - 1952 of the table          16 cells for each binade
    c = (|x| without its low 48 bits) | 2^47                     the centre of the cell
    r = |x| - c                                                  exact
    y = Σ t_k·r^k                                                Estrin's scheme, with FMA
    rnd(y with the sign of x)

The words of the binary64 of `x` are taken apart in the vector registers: the centre comes from
`x` alone and does not wait for the table.

Elsewhere (`Ends`) `|x| < lo` gives `rnd(x·kt)` and `hi ≤ |x| < ∞` gives `rnd(±kh)`, both computed and
one selected, as no branch predictor tells a tiny argument from a huge one. What is left, between `lo`
and `hi`, infinities and NaN, goes to the slow path, another program, called (`Mathri.IR.Fn1.cold`).
-/
module

public import Mathri.IR.SL.Mode
public import Mathri.IR.Cold
public import Mathri.Atan.F32.CR.CellPoly.Fn
public import Mathri.F64.Cvt
public import Mathri.F32.Word

@[expose] public section

namespace Mathri.Atan.Row

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (wordOf)
open Mathri.Atan (acpSgn acpSgnIR)

/-- The polynomial on `t_0, …, t_7, r`. -/
def ops : List SL.Op := sl% [t0, t1, t2, t3, t4, t5, t6, t7, r] {
  r2 := r * r;
  r4 := r2 * r2;
  a := fma(r, t7, t6);
  b := fma(r, t5, t4);
  h := fma(r2, a, b);
  c := fma(r, t3, t2);
  d := fma(r, t1, t0);
  l := fma(r2, c, d);
  y := fma(r4, h, l); }

/-- The word `k` of the row of `aw`. -/
def tabAt (T : List (BitVec 64)) (aw : BitVec 32) (k : Nat) : BitVec 64 :=
  T.getD ((((aw >>> 19) - 1952#32) <<< 3) ||| BitVec.ofNat 32 k).toNat 0

/-- The centre of the cell, from the word of the binary64 of `x`. -/
def centre (w : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits ((w &&& 0x7fff000000000000#64) ||| 0x0000800000000000#64).toNat

def magn (w : BitVec 64) : Binary64 := ExecFloat.Binary.ofNatBits (w &&& 0x7fffffffffffffff#64).toNat

/-- The inputs of `ops`, the latest first. -/
def inputs (m : Mode) (T : List (BitVec 64)) (aw : BitVec 32) (w : BitVec 64) : List Binary64 :=
  sub64M m (magn w) (centre w) ::
    ([7, 6, 5, 4, 3, 2, 1, 0].map fun k => SL.word (tabAt T aw k).toNat)

/-- `y ≈ F(|x|)`, in the mode `m`. -/
def ker (m : Mode) (T : List (BitVec 64)) (aw : BitVec 32) (w : BitVec 64) : Binary64 :=
  (SL.runM m ops (inputs m T aw w)).getD 0 (SL.word 0)

def word64 (y : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)

/-- `y ≥ 0` with the sign of the word `w`. -/
def withSign (w : BitVec 64) (y : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (word64 y ||| (w &&& 0x8000000000000000#64)).toNat

/-- Tiny and huge arguments: `x·kt` for the words of `|x|` below `lo`, `±kh` from `hi` on. -/
structure Ends where
  lo : BitVec 32
  hi : BitVec 32
  kt : Nat
  kh : Nat

/-- Whether the word of `|x|` is left to the slow path outside the rows: between `lo` and `hi`, or not
finite. -/
def Mid (E : Ends) (aw : BitVec 32) : Prop :=
  (aw - E.lo).toNat < (E.hi - E.lo).toNat ∨ ¬ aw.toNat < (0x7f800000#32).toNat

instance (E : Ends) (aw : BitVec 32) : Decidable (Mid E aw) := by unfold Mid; infer_instance

/-- The result on a tiny or a huge argument. -/
def outerF (m : Mode) (E : Ends) (x : Binary32) : Binary32 :=
  rndM m (if (wordOf x &&& 0x7fffffff#32).toNat < E.lo.toNat then mul64M m (extM m x) (f64w E.kt)
    else acpSgn (wordOf x) (f64w E.kh))

/-- The model of `ir` in the mode `m`. -/
def model (m : Mode) (T : List (BitVec 64)) (E : Ends) (slow : Binary32 → Binary32) (x : Binary32) :
    Binary32 :=
  let aw := wordOf x &&& 0x7fffffff#32
  if (aw - 0x3d000000#32).toNat < (0x03800000#32).toNat then
    rndM m (withSign (word64 (extM m x)) (ker m T aw (word64 (extM m x))))
  else if Mid E aw then slow x else outerF m E x

/-! ## The program -/

/-- The kernel in a context `[w, aw, …]`. -/
def kerIR (T : List (BitVec 64)) {Γ : List Ty} : Exp (.u64 :: .u32 :: Γ) .f64 :=
  -- j: the first word of the row
  .note (.rem "j = first word of the row of this cell (16 cells for each binade from 2^-5), 8
      coefficients t_k.") <|
  .let_ "j" (.shl (.isub (.shr (v# 1) 19) (.word 1952#32)) 3)
  (.let_ "t0" (.ofBits64 (.table "" T (.or (v# 0) (.word 0#32))))
  (.let_ "t1" (.ofBits64 (.table "" T (.or (v# 1) (.word 1#32))))
  (.let_ "t2" (.ofBits64 (.table "" T (.or (v# 2) (.word 2#32))))
  (.let_ "t3" (.ofBits64 (.table "" T (.or (v# 3) (.word 3#32))))
  (.let_ "t4" (.ofBits64 (.table "" T (.or (v# 4) (.word 4#32))))
  (.let_ "t5" (.ofBits64 (.table "" T (.or (v# 5) (.word 5#32))))
  (.let_ "t6" (.ofBits64 (.table "" T (.or (v# 6) (.word 6#32))))
  (.let_ "t7" (.ofBits64 (.table "" T (.or (v# 7) (.word 7#32))))
  -- r
  (.note (.rem "\nr = |x| - c, exact, c the centre of the cell, from the bits of x alone; then y
      = sum of t_k * r^k by Estrin's scheme.") <|
   .let_ "r" (.sub64 (.ofBits64 (.and (v# 9) (.word 0x7fffffffffffffff#64)))
      (.ofBits64 (.or (.and (v# 9) (.word 0x7fff000000000000#64)) (.word 0x0000800000000000#64))))
  (SL.compile (Γ := .u32 :: .u64 :: .u32 :: Γ) ops 9 (SL.varIR (SL.after ops 9) 0)))))))))))

/-- The program on `x`; `slow` is the slow path. -/
def ir (T : List (BitVec 64)) (E : Ends) (slow : Exp [.u32, .f32] .f32) : Exp [.f32] .f32 :=
  .note (.rem "Rows for 2^-5 <= |x| < 4, with no division, in any rounding mode. The sign of x is put
      on y.") <|
  .let_ "aw" (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x3d000000#32)) (.word 0x03800000#32)) true)
    (.let_ "w" (.bits64 (.ext (v# 1)))
    (.let_ "y" (kerIR T)
    (.rnd (.ofBits64 (.or (.bits64 (v# 0)) (.and (v# 1) (.word 0x8000000000000000#64)))))))
    (.note (.rem "Neither tiny nor huge, or not finite: the slow path.") <|
    .ite (.expect (.ult (.isub (v# 0) (.word E.lo)) (.word (E.hi - E.lo))) false) slow
    (.ite (.expect (.ult (v# 0) (.word 0x7f800000#32)) true)
      (.note (.rem "Tiny |x|: a multiple of x. Huge |x|: a constant. Both are computed and one is
          selected: a branch on them would be unpredictable.") <|
      .let_ "tiny" (.mul64 (.ext (v# 1)) (.f64 E.kt))
      (.let_ "ux" (.bits (v# 2))
      (.let_ "huge" (acpSgnIR (.opq64 (.f64 E.kh)))
      (.rnd (.ite (.ult (v# 3) (.word E.lo)) (v# 2) (v# 0))))))
      slow)))

private theorem ops_eval (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (ρ : Env (SL.Ctx Γ 9)) :
    (SL.compile ops 9 (SL.varIR (SL.after ops 9) 0)).evalM m pool ρ =
      (SL.runM m ops (SL.vals 9 ρ)).getD 0 (SL.word 0) := by
  rw [SL.compile_evalM, SL.varIR_runM]

private theorem kerIR_eval (m : Mode) {T : List (BitVec 64)} (hT : T.length = 1024) {Γ : List Ty}
    (w : BitVec 64) (aw : BitVec 32) (ρ : Env Γ)
    (haw : ((aw >>> 19) - 1952#32).toNat < 112) :
    (kerIR T).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons aw ρ)) =
      ker m T aw w := by
  have hj : ∀ k < 8, ((((aw >>> 19) - 1952#32) <<< 3) ||| BitVec.ofNat 32 k).toNat % T.length =
      ((((aw >>> 19) - 1952#32) <<< 3) ||| BitVec.ofNat 32 k).toNat := by
    intro k hk
    rw [hT]
    apply Nat.mod_eq_of_lt
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    refine Nat.or_lt_two_pow (n := 10) ?_ (by omega)
    rw [Nat.shiftLeft_eq]; omega
  simp only [kerIR, Exp.evalM, Env.get]
  rw [hj 0 (by norm_num), hj 1 (by norm_num), hj 2 (by norm_num), hj 3 (by norm_num),
    hj 4 (by norm_num), hj 5 (by norm_num), hj 6 (by norm_num), hj 7 (by norm_num)]
  exact ops_eval m _ (Γ := .u32 :: .u64 :: .u32 :: Γ) _

private theorem acpSgnIR_evalM (m : Mode) {Γ : List Ty} (y : Exp (.u32 :: Γ) .f64)
    (ux : BitVec 32) (ρ : Env Γ) :
    (acpSgnIR y).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) =
      acpSgn ux (y.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ)) := by
  simp only [acpSgnIR, Exp.evalM, Env.get, decide_eq_true_eq]
  unfold acpSgn
  rfl

/-- **The program is the model**, in every mode. -/
theorem ir_evalM (m : Mode) {T : List (BitVec 64)} (hT : T.length = 1024) (E : Ends)
    (slow : Exp [.u32, .f32] .f32) (f : Binary32 → Binary32)
    (hs : ∀ (x : Binary32) (u : BitVec 32),
      slow.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons u (.cons x .nil)) = f x) (x : Binary32) :
    (ir T E slow).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = model m T E f x := by
  simp only [ir, Exp.evalM, Env.get, decide_eq_true_eq, hs, acpSgnIR_evalM]
  unfold model
  dsimp only
  change (if ((wordOf x &&& 0x7fffffff#32) - 0x3d000000#32).toNat < (0x03800000#32).toNat then _
    else _) = _
  by_cases h : ((wordOf x &&& 0x7fffffff#32) - 0x3d000000#32).toNat < (0x03800000#32).toNat
  · rw [ite_eq_left h, ite_eq_left h, kerIR_eval m hT]
    · rfl
    · generalize wordOf x &&& 0x7fffffff#32 = a at h ⊢
      bv_omega
  rw [ite_eq_right h, ite_eq_right h]
  change (if ((wordOf x &&& 0x7fffffff#32) - E.lo).toNat < (E.hi - E.lo).toNat then f x
    else if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then outerF m E x else f x) = _
  unfold Mid
  by_cases h1 : ((wordOf x &&& 0x7fffffff#32) - E.lo).toNat < (E.hi - E.lo).toNat
  · rw [ite_eq_left h1, ite_eq_left (.inl h1)]
  by_cases h2 : (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (not_or.2 ⟨h1, not_not.2 h2⟩)]
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left (.inr h2)]

end Mathri.Atan.Row
