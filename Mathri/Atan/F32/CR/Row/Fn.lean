/-
The binary32 arctangent (`atanf`, and `atanpif` with other tables) by one polynomial for each of
112 cells, with no division (docs/atanf.md, "Rows"), in round-to-nearest:

    aw = bits(x) & 0x7fffffff                                    2^-5 ≤ |x| < 4, else the slow path
    t_0 … t_7 = the row i = aw/2^19 - 1952 of the table          16 cells for each binade
    c = (|x| without its low 48 bits) | 2^47                     the centre of the cell
    r = |x| - c                                                  exact
    y = Σ t_k·r^k                                                Estrin's scheme, with FMA
    rnd(y with the sign of x)

The words of the binary64 of `x` are taken apart in the vector registers: the centre comes from
`x` alone and does not wait for the table. The slow path is another program, called
(`Mathri.IR.Fn1.cold`).
-/
module

public import Mathri.IR.SL
public import Mathri.IR.Cold
public import Mathri.F64.Cvt
public import Mathri.F32.Word

@[expose] public section

namespace Mathri.Atan.Row

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (wordOf)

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
def inputs (T : List (BitVec 64)) (aw : BitVec 32) (w : BitVec 64) : List Binary64 :=
  (magn w - centre w) :: ([7, 6, 5, 4, 3, 2, 1, 0].map fun k => SL.word (tabAt T aw k).toNat)

/-- `y ≈ F(|x|)`. -/
def ker (T : List (BitVec 64)) (aw : BitVec 32) (w : BitVec 64) : Binary64 :=
  (SL.run ops (inputs T aw w)).getD 0 (SL.word 0)

def word64 (y : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)

/-- `y ≥ 0` with the sign of the word `w`. -/
def withSign (w : BitVec 64) (y : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (word64 y ||| (w &&& 0x8000000000000000#64)).toNat

/-- The model of `ir`. -/
def model (T : List (BitVec 64)) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  let aw := wordOf x &&& 0x7fffffff#32
  if (aw - 0x3d000000#32).toNat < (0x03800000#32).toNat then
    rndF (withSign (word64 (extF x)) (ker T aw (word64 (extF x))))
  else slow x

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

/-- The program in round-to-nearest, on `x`; `slow` is the slow path. -/
def ir (T : List (BitVec 64)) (slow : Exp [.u32, .f32] .f32) : Exp [.f32] .f32 :=
  .note (.rem "Rows for 2^-5 <= |x| < 4, with no division; every other x goes to the slow path.
      The sign of x is put on y.") <|
  .let_ "aw" (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x3d000000#32)) (.word 0x03800000#32)) true)
    (.let_ "w" (.bits64 (.ext (v# 1)))
    (.let_ "y" (kerIR T)
    (.rnd (.ofBits64 (.or (.bits64 (v# 0)) (.and (v# 1) (.word 0x8000000000000000#64)))))))
    slow)

private theorem ops_eval (pool : Nat → Binary32) {Γ : List Ty} (ρ : Env (SL.Ctx Γ 9)) :
    (SL.compile ops 9 (SL.varIR (SL.after ops 9) 0)).evalP pool ρ =
      (SL.run ops (SL.vals 9 ρ)).getD 0 (SL.word 0) := by
  rw [SL.compile_eval, SL.varIR_run]

private theorem kerIR_eval {T : List (BitVec 64)} (hT : T.length = 1024) {Γ : List Ty}
    (w : BitVec 64) (aw : BitVec 32) (ρ : Env Γ)
    (haw : ((aw >>> 19) - 1952#32).toNat < 112) :
    (kerIR T).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons aw ρ)) =
      ker T aw w := by
  have hj : ∀ k < 8, ((((aw >>> 19) - 1952#32) <<< 3) ||| BitVec.ofNat 32 k).toNat % T.length =
      ((((aw >>> 19) - 1952#32) <<< 3) ||| BitVec.ofNat 32 k).toNat := by
    intro k hk
    rw [hT]
    apply Nat.mod_eq_of_lt
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    refine Nat.or_lt_two_pow (n := 10) ?_ (by omega)
    rw [Nat.shiftLeft_eq]; omega
  simp only [kerIR, Exp.evalP, Env.get]
  rw [hj 0 (by norm_num), hj 1 (by norm_num), hj 2 (by norm_num), hj 3 (by norm_num),
    hj 4 (by norm_num), hj 5 (by norm_num), hj 6 (by norm_num), hj 7 (by norm_num)]
  exact ops_eval _ (Γ := .u32 :: .u64 :: .u32 :: Γ) _

/-- **The program is the model.** -/
theorem ir_eval {T : List (BitVec 64)} (hT : T.length = 1024) (slow : Exp [.u32, .f32] .f32)
    (f : Binary32 → Binary32) (hs : ∀ (x : Binary32) (u : BitVec 32),
      slow.eval (.cons u (.cons x .nil)) = f x) (x : Binary32) :
    (ir T slow).eval (.cons x .nil) = model T f x := by
  unfold Exp.eval at hs ⊢
  simp only [ir, Exp.evalP, Env.get, decide_eq_true_eq, hs]
  unfold model
  dsimp only
  change (if ((wordOf x &&& 0x7fffffff#32) - 0x3d000000#32).toNat < (0x03800000#32).toNat then _
    else _) = _
  split_ifs with h
  · rw [kerIR_eval hT]
    · rfl
    · generalize wordOf x &&& 0x7fffffff#32 = a at h ⊢
      bv_omega
  · rfl

end Mathri.Atan.Row
