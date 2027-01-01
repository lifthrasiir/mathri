/-
The binary32 arcsine and arccosine (`asinf`, `acosf`, and `asinpif`, `acospif` with other tables) by
one polynomial for each of 96 cells and one square root (docs/atanf.md, "Rows"), in the caller's
rounding mode, whatever it is:

    aw = bits(x) & 0x7fffffff                                    2^-6 ≤ |x| < 1, else the slow path
    c_0 … c_5, D, M = the row i = aw/2^19 - 1936 of the table    16 cells for each binade
    a = |x|,  f = √(1 - a)                                       1 - a is exact
    u = x where M is all ones, f with the sign of x where M is the sign bit
    p = c_0 + a·((c_1 + c_2·a) + a²·((c_3 + c_4·a) + a²·c_5))    with FMA
    d = D with the sign of x
    asin:  rnd(fma(-u, p, d)),   acos:  rnd(fma(u, p, H - d))    H = RN(κ·π/2)

`u·p` stands for `d - κ·arcsin x` in both forms: `D = 0` and `p ≈ -κ·arcsin(a)/a` for the first
rows, `p ≈ (D - κ·arcsin a)/√(1 - a)` for the others. `c_0` is added last, so that only the last of
the additions rounds a value near 1. `1 - a` and `H - d` are exact in every mode. The other inputs take
another program, `rest`.
-/
module

public import Mathri.IR.SL
public import Mathri.IR.SL.Mode
public import Mathri.IR.Cold
public import Mathri.F64.Cvt
public import Mathri.F64.Mode
public import Mathri.F32.Word

@[expose] public section

namespace Mathri.Atan.ArcRow

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (wordOf)

/-- The polynomial on `c_0, …, c_5, a`. -/
def ops : List SL.Op := sl% [c0, c1, c2, c3, c4, c5, a] {
  a2 := a * a;
  h := fma(a, c4, c3);
  l := fma(a, c2, c1);
  q := fma(a2, c5, h);
  r := fma(a2, q, l);
  p := fma(a, r, c0); }

/-- The word `k` of the row of `aw`. -/
def tabAt (T : List (BitVec 64)) (aw : BitVec 32) (k : Nat) : BitVec 64 :=
  T.getD ((((aw >>> 19) - 1936#32) <<< 3) ||| BitVec.ofNat 32 k).toNat 0

def word64 (y : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)

def ofW (w : BitVec 64) : Binary64 := ExecFloat.Binary.ofNatBits w.toNat

/-- `d`: `D` with the sign of `x`. -/
def signD (D w : BitVec 64) : Binary64 := ofW (D ||| (w &&& 0x8000000000000000#64))

/-- `|x|`, from the word of the binary64 of `x`. -/
def magn (w : BitVec 64) : Binary64 := ofW (w &&& 0x7fffffffffffffff#64)

section
variable (m : Mode)

/-- `f = √(1 - |x|)` in the mode `m`. -/
def root (w : BitVec 64) : Binary64 :=
  ExecFloat.Binary.sqrt (ExecFloat.Binary.sub (SL.word 0x3ff0000000000000) (magn w) m) m

/-- `u`: the bits of `x` where the mask has ones, else those of `f`. -/
def pickU (M w : BitVec 64) : Binary64 :=
  ofW ((w &&& M) ||| (word64 (root m w) &&& (M ^^^ 0xffffffffffffffff#64)))

/-- `p` in the mode `m`. -/
def poly (T : List (BitVec 64)) (aw : BitVec 32) (w : BitVec 64) : Binary64 :=
  (SL.runM m ops (magn w :: ([5, 4, 3, 2, 1, 0].map fun k => SL.word (tabAt T aw k).toNat))).getD 0
    (SL.word 0)

/-- The result before the last conversion: `none` for the arcsine, the word of `H` for the
arccosine. -/
def kerM (T : List (BitVec 64)) (H : Option Nat) (aw : BitVec 32) (w : BitVec 64) : Binary64 :=
  let u := pickU m (tabAt T aw 7) w
  let p := poly m T aw w
  let d := signD (tabAt T aw 6) w
  match H with
  | none => ExecFloat.Binary.fma (-u) p d m
  | some h => ExecFloat.Binary.fma u p (ExecFloat.Binary.sub (SL.word h) d m) m

/-- The model of `ir` in the mode `m`. -/
def model (T : List (BitVec 64)) (H : Option Nat) (rest : Binary32 → Binary32) (x : Binary32) :
    Binary32 :=
  let aw := wordOf x &&& 0x7fffffff#32
  if (aw - 0x3c800000#32).toNat < (0x03000000#32).toNat then
    rndM m (kerM m T H aw (word64 (extM m x)))
  else rest x

end

/-- `kerM` in round-to-nearest. -/
def ker (T : List (BitVec 64)) (H : Option Nat) (aw : BitVec 32) (w : BitVec 64) : Binary64 :=
  kerM .nearest T H aw w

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
  (.let_ "a" (v# 9)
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
  (.let_ "u" (v# 2) (.let_ "p" (v# 2) (.let_ "d" (v# 2) (lastIR H))))))))))

/-- The program on `x`; `rest` is the program of the other inputs, on `[aw, x]`. -/
def ir (T : List (BitVec 64)) (H : Option Nat) (rest : Exp [.u32, .f32] .f32) : Exp [.f32] .f32 :=
  .note (.rem "Rows for 2^-6 <= |x| < 1, in every rounding mode.") <|
  .let_ "aw" (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x3c800000#32)) (.word 0x03000000#32)) true)
    (.let_ "w" (.bits64 (.ext (v# 1))) (.rnd (kerIR T H)))
    rest)

private theorem ops_eval (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (ρ : Env (SL.Ctx Γ 7)) :
    (SL.compile ops 7 (SL.varIR (SL.after ops 7) 0)).evalM m pool ρ =
      (SL.runM m ops (SL.vals 7 ρ)).getD 0 (SL.word 0) := by
  rw [SL.compile_evalM, SL.varIR_runM]

private theorem row_mod {T : List (BitVec 64)} (hT : T.length = 1024) {aw : BitVec 32}
    (haw : ((aw >>> 19) - 1936#32).toNat < 96) (k : ℕ) (hk : k < 8) :
    ((((aw >>> 19) - 1936#32) <<< 3) ||| BitVec.ofNat 32 k).toNat % T.length =
      ((((aw >>> 19) - 1936#32) <<< 3) ||| BitVec.ofNat 32 k).toNat := by
  rw [hT]
  apply Nat.mod_eq_of_lt
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  refine Nat.or_lt_two_pow (n := 10) ?_ (by omega)
  rw [Nat.shiftLeft_eq]; omega

private theorem polyIR_evalM (m : Mode) {T : List (BitVec 64)} (hT : T.length = 1024) {Γ : List Ty}
    (aw : BitVec 32) (u a f : Binary64) (M : BitVec 64) (ρ : Env Γ)
    (haw : ((aw >>> 19) - 1936#32).toNat < 96) :
    (polyIR T).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons u (.cons M (.cons f (.cons a (.cons (((aw >>> 19) - 1936#32) <<< 3) ρ))))) =
      (SL.runM m ops (a :: ([5, 4, 3, 2, 1, 0].map fun k => SL.word (tabAt T aw k).toNat))).getD 0
        (SL.word 0) := by
  simp only [polyIR, Exp.evalM, Env.get]
  rw [row_mod hT haw 0 (by norm_num), row_mod hT haw 1 (by norm_num), row_mod hT haw 2 (by norm_num),
    row_mod hT haw 3 (by norm_num), row_mod hT haw 4 (by norm_num), row_mod hT haw 5 (by norm_num)]
  exact ops_eval m _ (Γ := .f64 :: .u64 :: .f64 :: .f64 :: .u32 :: Γ) _

theorem kerIR_evalM (m : Mode) {T : List (BitVec 64)} (hT : T.length = 1024) (H : Option Nat)
    {Γ : List Ty} (w : BitVec 64) (aw : BitVec 32) (ρ : Env Γ)
    (haw : ((aw >>> 19) - 1936#32).toNat < 96) :
    (kerIR T H).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons aw ρ)) =
      kerM m T H aw w := by
  simp only [kerIR, Exp.evalM, Env.get]
  rw [polyIR_evalM m hT aw _ _ _ _ _ haw, row_mod hT haw 6 (by norm_num), row_mod hT haw 7 (by norm_num)]
  cases H <;> rfl

theorem kerIR_eval {T : List (BitVec 64)} (hT : T.length = 1024) (H : Option Nat)
    {Γ : List Ty} (w : BitVec 64) (aw : BitVec 32) (ρ : Env Γ)
    (haw : ((aw >>> 19) - 1936#32).toNat < 96) :
    (kerIR T H).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons aw ρ)) =
      ker T H aw w := by
  rw [← Exp.evalM_nearest]; exact kerIR_evalM .nearest hT H w aw ρ haw

/-- **The program in the mode `m` is the model.** -/
theorem ir_evalM (m : Mode) {T : List (BitVec 64)} (hT : T.length = 1024) (H : Option Nat)
    (rest : Exp [.u32, .f32] .f32) (x : Binary32) :
    (ir T H rest).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      model m T H (fun x => rest.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (wordOf x &&& 0x7fffffff#32) (.cons x .nil))) x := by
  simp only [ir, Exp.evalM, Env.get, decide_eq_true_eq]
  unfold model
  dsimp only
  change (if ((wordOf x &&& 0x7fffffff#32) - 0x3c800000#32).toNat < (0x03000000#32).toNat then _
    else _) = _
  split_ifs with h
  · rw [kerIR_evalM m hT]
    · rfl
    · generalize wordOf x &&& 0x7fffffff#32 = a at h ⊢
      bv_omega
  · rfl

end Mathri.Atan.ArcRow
