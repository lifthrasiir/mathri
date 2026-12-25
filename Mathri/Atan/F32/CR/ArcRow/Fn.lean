/-
The binary32 arcsine and arccosine (`asinf`, `acosf`, and `asinpif`, `acospif` with other tables) by
one polynomial for each of 96 cells and one square root (docs/atanf.md, "Rows"), in
round-to-nearest:

    aw = bits(x) & 0x7fffffff                                    2^-6 ≤ |x| < 1, else the slow path
    c_0 … c_5, D, M = the row i = aw/2^19 - 1936 of the table    16 cells for each binade
    a = |x|,  f = √(1 - a)                                       1 - a is exact
    u = x where M is all ones, f with the sign of x where M is the sign bit
    p = Σ c_k·a^k                                                Estrin's scheme, with FMA
    d = D with the sign of x
    asin:  rnd(fma(-u, p, d)),   acos:  rnd(fma(u, p, H - d))    H = RN(κ·π/2)

`u·p` stands for `d - κ·arcsin x` in both forms: `D = 0` and `p ≈ -κ·arcsin(a)/a` for the first
rows, `p ≈ (D - κ·arcsin a)/√(1 - a)` for the others. The slow path is another program, called.
-/
module

public import Mathri.IR.SL
public import Mathri.IR.Cold
public import Mathri.F64.Cvt
public import Mathri.F32.Word

@[expose] public section

namespace Mathri.Atan.ArcRow

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (wordOf)

/-- The polynomial on `c_0, …, c_5, a`. -/
def ops : List SL.Op := sl% [c0, c1, c2, c3, c4, c5, a] {
  a2 := a * a;
  h := fma(a, c5, c4);
  m := fma(a, c3, c2);
  q := fma(a2, h, m);
  l := fma(a, c1, c0);
  p := fma(a2, q, l); }

/-- The word `k` of the row of `aw`. -/
def tabAt (T : List (BitVec 64)) (aw : BitVec 32) (k : Nat) : BitVec 64 :=
  T.getD ((((aw >>> 19) - 1936#32) <<< 3) ||| BitVec.ofNat 32 k).toNat 0

def word64 (y : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)

def ofW (w : BitVec 64) : Binary64 := ExecFloat.Binary.ofNatBits w.toNat

/-- `|x|`, from the word of the binary64 of `x`. -/
def magn (w : BitVec 64) : Binary64 := ofW (w &&& 0x7fffffffffffffff#64)

/-- `f = √(1 - |x|)`. -/
def root (w : BitVec 64) : Binary64 := ExecFloat.Binary.sqrt (SL.word 0x3ff0000000000000 - magn w)

/-- `u`: the bits of `x` where the mask has ones, else those of `f`. -/
def pickU (M w : BitVec 64) : Binary64 :=
  ofW ((w &&& M) ||| (word64 (root w) &&& (M ^^^ 0xffffffffffffffff#64)))

/-- `d`: `D` with the sign of `x`. -/
def signD (D w : BitVec 64) : Binary64 := ofW (D ||| (w &&& 0x8000000000000000#64))

/-- `p`. -/
def poly (T : List (BitVec 64)) (aw : BitVec 32) (w : BitVec 64) : Binary64 :=
  (SL.run ops (magn w :: ([5, 4, 3, 2, 1, 0].map fun k => SL.word (tabAt T aw k).toNat))).getD 0
    (SL.word 0)

/-- The result before the last conversion: `none` for the arcsine, the word of `H` for the
arccosine. -/
def ker (T : List (BitVec 64)) (H : Option Nat) (aw : BitVec 32) (w : BitVec 64) : Binary64 :=
  let u := pickU (tabAt T aw 7) w
  let p := poly T aw w
  let d := signD (tabAt T aw 6) w
  match H with
  | none => ExecFloat.Binary.fma (-u) p d
  | some h => ExecFloat.Binary.fma u p (SL.word h - d)

/-- The model of `ir`. -/
def model (T : List (BitVec 64)) (H : Option Nat) (slow : Binary32 → Binary32) (x : Binary32) :
    Binary32 :=
  let aw := wordOf x &&& 0x7fffffff#32
  if (aw - 0x3c800000#32).toNat < (0x03000000#32).toNat then rndF (ker T H aw (word64 (extF x)))
  else slow x

/-! ## The program -/

/-- The last operation in a context `[d, p, u, …]`. -/
def lastIR (H : Option Nat) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  match H with
  | none => .fma64 (.neg64 (v# 2)) (v# 1) (v# 0)
  | some h => .fma64 (v# 2) (v# 1) (.sub64 (.f64 h) (v# 0))

/-- `p` in a context `[u, M, f, a, j, …]`, `j` the first word of the row. -/
def polyIR (T : List (BitVec 64)) {Γ : List Ty} :
    Exp (.f64 :: .u64 :: .f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "The six coefficients of the row.") <|
  .let_ "c0" (.ofBits64 (.table "" T (.or (v# 4) (.word 0#32))))
  (.let_ "c1" (.ofBits64 (.table "" T (.or (v# 5) (.word 1#32))))
  (.let_ "c2" (.ofBits64 (.table "" T (.or (v# 6) (.word 2#32))))
  (.let_ "c3" (.ofBits64 (.table "" T (.or (v# 7) (.word 3#32))))
  (.let_ "c4" (.ofBits64 (.table "" T (.or (v# 8) (.word 4#32))))
  (.let_ "c5" (.ofBits64 (.table "" T (.or (v# 9) (.word 5#32))))
  (.let_ "" (v# 9)
  (SL.compile (Γ := .f64 :: .u64 :: .f64 :: .f64 :: .u32 :: Γ) ops 7
    (SL.varIR (SL.after ops 7) 0))))))))

/-- The kernel in a context `[w, aw, …]`. -/
def kerIR (T : List (BitVec 64)) (H : Option Nat) {Γ : List Ty} : Exp (.u64 :: .u32 :: Γ) .f64 :=
  -- j: the first word of the row; a; f
  .note (.rem "j = first word of the row of this cell (16 cells for each binade from 2^-6).
      a = |x|, f = sqrt(1 - a); 1 - a is exact.") <|
  .let_ "j" (.shl (.isub (.shr (v# 1) 19) (.word 1936#32)) 3)
  (.let_ "a" (.ofBits64 (.and (v# 1) (.word 0x7fffffffffffffff#64)))
  (.let_ "f" (.sqrt64 (.sub64 (.f64 0x3ff0000000000000) (v# 0)))
  -- the mask, u
  (.note (.rem "u = x where the mask M is all ones (the first rows), else f with the sign of x
      (M = sign bit).") <|
   .let_ "M" (.table "" T (.or (v# 2) (.word 7#32)))
  (.let_ "u" (.ofBits64 (.or (.and (v# 4) (v# 0))
      (.and (.bits64 (v# 1)) (.xor (v# 0) (.word 0xffffffffffffffff#64)))))
  (.note (.rem "\np = sum of c_k * a^k; asin(x) is d - u*p, acos(x) is H - d + u*p, with d = D
      given the sign of x.") <|
   .let_ "p" (polyIR T)
  -- d
  (.let_ "d" (.ofBits64 (.or (.table "" T (.or (v# 5) (.word 6#32)))
      (.and (v# 6) (.word 0x8000000000000000#64))))
  -- u, p, d on top
  (.let_ "" (v# 2) (.let_ "" (v# 2) (.let_ "" (v# 2) (lastIR H))))))))))

/-- The program in round-to-nearest, on `x`; `slow` is the slow path. -/
def ir (T : List (BitVec 64)) (H : Option Nat) (slow : Exp [.u32, .f32] .f32) : Exp [.f32] .f32 :=
  .note (.rem "Rows for 2^-6 <= |x| < 1; every other x goes to the slow path.") <|
  .let_ "aw" (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x3c800000#32)) (.word 0x03000000#32)) true)
    (.let_ "w" (.bits64 (.ext (v# 1))) (.rnd (kerIR T H)))
    slow)

private theorem ops_eval (pool : Nat → Binary32) {Γ : List Ty} (ρ : Env (SL.Ctx Γ 7)) :
    (SL.compile ops 7 (SL.varIR (SL.after ops 7) 0)).evalP pool ρ =
      (SL.run ops (SL.vals 7 ρ)).getD 0 (SL.word 0) := by
  rw [SL.compile_eval, SL.varIR_run]

private theorem row_mod {T : List (BitVec 64)} (hT : T.length = 1024) {aw : BitVec 32}
    (haw : ((aw >>> 19) - 1936#32).toNat < 96) (k : ℕ) (hk : k < 8) :
    ((((aw >>> 19) - 1936#32) <<< 3) ||| BitVec.ofNat 32 k).toNat % T.length =
      ((((aw >>> 19) - 1936#32) <<< 3) ||| BitVec.ofNat 32 k).toNat := by
  rw [hT]
  apply Nat.mod_eq_of_lt
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  refine Nat.or_lt_two_pow (n := 10) ?_ (by omega)
  rw [Nat.shiftLeft_eq]; omega

private theorem polyIR_eval {T : List (BitVec 64)} (hT : T.length = 1024) {Γ : List Ty}
    (aw : BitVec 32) (u a f : Binary64) (M : BitVec 64) (ρ : Env Γ)
    (haw : ((aw >>> 19) - 1936#32).toNat < 96) :
    (polyIR T).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons u (.cons M (.cons f (.cons a (.cons (((aw >>> 19) - 1936#32) <<< 3) ρ))))) =
      (SL.run ops (a :: ([5, 4, 3, 2, 1, 0].map fun k => SL.word (tabAt T aw k).toNat))).getD 0
        (SL.word 0) := by
  simp only [polyIR, Exp.evalP, Env.get]
  rw [row_mod hT haw 0 (by norm_num), row_mod hT haw 1 (by norm_num), row_mod hT haw 2 (by norm_num),
    row_mod hT haw 3 (by norm_num), row_mod hT haw 4 (by norm_num), row_mod hT haw 5 (by norm_num)]
  exact ops_eval _ (Γ := .f64 :: .u64 :: .f64 :: .f64 :: .u32 :: Γ) _

private theorem kerIR_eval {T : List (BitVec 64)} (hT : T.length = 1024) (H : Option Nat)
    {Γ : List Ty} (w : BitVec 64) (aw : BitVec 32) (ρ : Env Γ)
    (haw : ((aw >>> 19) - 1936#32).toNat < 96) :
    (kerIR T H).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons aw ρ)) =
      ker T H aw w := by
  simp only [kerIR, Exp.evalP, Env.get]
  rw [polyIR_eval hT aw _ _ _ _ _ haw, row_mod hT haw 6 (by norm_num), row_mod hT haw 7 (by norm_num)]
  cases H <;> rfl

/-- **The program is the model.** -/
theorem ir_eval {T : List (BitVec 64)} (hT : T.length = 1024) (H : Option Nat)
    (slow : Exp [.u32, .f32] .f32) (f : Binary32 → Binary32)
    (hs : ∀ (x : Binary32) (u : BitVec 32), slow.eval (.cons u (.cons x .nil)) = f x) (x : Binary32) :
    (ir T H slow).eval (.cons x .nil) = model T H f x := by
  unfold Exp.eval at hs ⊢
  simp only [ir, Exp.evalP, Env.get, decide_eq_true_eq, hs]
  unfold model
  dsimp only
  change (if ((wordOf x &&& 0x7fffffff#32) - 0x3c800000#32).toNat < (0x03000000#32).toNat then _
    else _) = _
  split_ifs with h
  · rw [kerIR_eval hT]
    · rfl
    · generalize wordOf x &&& 0x7fffffff#32 = a at h ⊢
      bv_omega
  · rfl

end Mathri.Atan.ArcRow
