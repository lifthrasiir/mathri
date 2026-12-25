/-
The programs of `lambertw0f` and `lambertwm1f`: the MathriIR terms, their models on the kernels
(`Mathri.Special.Lambertw0.F32.Kernel`), and that the terms compute the models. In binary64 on `d = x`:

    W₀:    1/8 < x < ∞            16·row_L(log d + 3)
           |x| ≤ 1/8              d·q(d)
           -1/e ≤ x < -1/8        t = √(2(e·d + 1));  -small(t) for t < 1/2, else -16·row_T(t)
           +∞: +∞;  otherwise NaN
    W₋₁:   -1/e ≤ x ≤ -3/16       t likewise;  -small(-t) or -16·row_T(t), the rows from 16 on
           -3/16 < x < 0          -16·row_M(-log(-d))
           -0: -∞;  otherwise NaN

No FMA. The tests are on the word of `x`: `t < 1/2` exactly from the word `0x3ea4cf5c` of `|x|` on.
-/
module

public import Mathri.Special.Lambertw0.F32.Kernel
public import Mathri.Special.Lambertw0.F32.Data
public import Mathri.Special.Erfinv.F64.Tail
public import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Special.Lambertw0

open Mathri.IR Mathri.F64 Mathri.Special.Erfinv FloatLib.Floats
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalP)

/-- `16`. -/
def w16 : ℕ := 0x4030000000000000
/-- `e`. -/
def wE : ℕ := 0x4005bf0a8b145769
/-- `3`. -/
def w3 : ℕ := 0x4008000000000000

/-! ## The terms -/

/-- `16·row(z)`, the row of `z` counted from `off`. -/
def rowBody (T : List (BitVec 64)) (off : ℕ) : Exp [.f64] .f64 :=
  .let_ "r" (.shl (.iadd (.isub (.trunc (.shr (.bits64 (v# 0)) 49)) (.word 8176#32))
    (.word (BitVec.ofNat 32 off))) 4) <|
  -- [r, z]
  .let_ "v" (.sub64 (.mul64 (v# 1) (tabE T (v# 0) 0)) (tabE T (v# 0) 1)) <|
  -- [v, r, z]
  .mul64 (.f64 w16) (.add64 (tabE T (v# 1) 2) (.mul64 (v# 0)
    (hornerT (v# 0) ((List.range 10).map fun k => tabE T (v# 1) (k + 3)))))

/-- `c₀ + v·(c₁ + …)`. -/
def polyBody (S : List ℕ) : Exp [.f64] .f64 :=
  .add64 (.f64 (S.getD 0 0)) (.mul64 (v# 0) (hornerIR (v# 0) (S.drop 1)))

/-- `log`. -/
def logC {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) "lambertw_log" .dontCare logIR (.tcons a .tnil)

/-- `√(2(e·d + 1))`. -/
def tBody : Exp [.f64] .f64 :=
  .let_ "" (.add64 (.mul64 (.f64 wE) (v# 0)) (.f64 wOne64)) (.sqrt64 (.add64 (v# 0) (v# 0)))

def call1 (nm : String) (B : Exp [.f64] .f64) {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) nm .dontCare B (.tcons a .tnil)

/-- NaN, raising invalid. -/
def nan32 : Exp [.u32, .f32] .f32 := .flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32))

/-- `lambertw0f`. -/
def w0IR (TL TT : List (BitVec 64)) (S Z : List ℕ) : Exp [.f32] .f32 :=
  .let_ "ux" (.bits (v# 0)) <|
  -- [ux, x]
  .ite (.ult (.isub (v# 0) (.word 0x3e000001#32)) (.word 0x417fffff#32))
    (.rnd (call1 "lambertw0_log_row" (rowBody TL 0) (.add64 (logC (.ext (v# 1))) (.f64 w3)))) <|
  .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x3e000001#32))
    (.rnd (.mul64 (.ext (v# 1)) (call1 "lambertw0_zero" (polyBody Z) (.mul64 (.f64 w4) (.ext (v# 1)))))) <|
  .ite (.ult (.isub (v# 0) (.word 0xbea4cf5c#32)) (.word 0x178b56#32))
    (.rnd (.neg64 (call1 "lambertw_branch" (polyBody S) (call1 "lambertw_t" tBody (.ext (v# 1)))))) <|
  .ite (.ult (.isub (v# 0) (.word 0xbe000001#32)) (.word 0xa4cf5b#32))
    (.rnd (.neg64 (call1 "lambertw0_t_row" (rowBody TT 0) (call1 "lambertw_t" tBody (.ext (v# 1)))))) <|
  .ite (.eq (v# 0) (.word 0x7f800000#32)) (v# 1) nan32

/-- `lambertwm1f`. -/
def wm1IR (TM TT : List (BitVec 64)) (S : List ℕ) : Exp [.f32] .f32 :=
  .let_ "" (.bits (v# 0)) <|
  .ite (.ult (.isub (v# 0) (.word 0x80000001#32)) (.word 0x3e3fffff#32))
    (.rnd (.neg64 (call1 "lambertwm1_log_row" (rowBody TM 0) (.neg64 (logC (.neg64 (.ext (v# 1)))))))) <|
  .ite (.ult (.isub (v# 0) (.word 0xbea4cf5c#32)) (.word 0x178b56#32))
    (.rnd (.neg64 (call1 "lambertw_branch" (polyBody S)
      (.neg64 (call1 "lambertw_t" tBody (.ext (v# 1))))))) <|
  .ite (.ult (.isub (v# 0) (.word 0xbe400000#32)) (.word 0x64cf5c#32))
    (.rnd (.neg64 (call1 "lambertwm1_t_row" (rowBody TT 16) (call1 "lambertw_t" tBody (.ext (v# 1)))))) <|
  .ite (.eq (v# 0) (.word 0x80000000#32)) (.flag .divByZero (v# 1) (.ofBits (.word 0xff800000#32))) nan32

/-! ## The models -/

def ev (B : Exp [.f64] .f64) (z : Binary64) : Binary64 :=
  B.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons z .nil)

/-- `log`'s value. -/
def lg (z : Binary64) : Binary64 := Log.F64.Inst.p0NoFma.fn.run z

/-- `t`'s value. -/
def tV (d : Binary64) : Binary64 :=
  ExecFloat.Binary.sqrt ((f64w wE * d + f64w wOne64) + (f64w wE * d + f64w wOne64))

def nanV : Binary32 := ExecFloat.Binary.ofNatBits 0x7fc00000

/-- The model of `lambertw0f`. -/
def w0F (TL TT : List (BitVec 64)) (S Z : List ℕ) (x : Binary32) : Binary32 :=
  let w := ExecFloat.Binary.toNatBits x
  if 0x3e000001 ≤ w ∧ w < 0x7f800000 then rndF (ev (rowBody TL 0) (lg (extF x) + f64w w3))
  else if w % 2 ^ 31 < 0x3e000001 then rndF (zeroK Z (extF x))
  else if 0xbea4cf5c ≤ w ∧ w < 0xbebc5ab2 then rndF (-smallK S (tV (extF x)))
  else if 0xbe000001 ≤ w ∧ w < 0xbea4cf5c then rndF (-ev (rowBody TT 0) (tV (extF x)))
  else if w = 0x7f800000 then x else nanV

/-- The model of `lambertwm1f`. -/
def wm1F (TM TT : List (BitVec 64)) (S : List ℕ) (x : Binary32) : Binary32 :=
  let w := ExecFloat.Binary.toNatBits x
  if 0x80000001 ≤ w ∧ w < 0xbe400000 then rndF (-ev (rowBody TM 0) (-lg (-extF x)))
  else if 0xbea4cf5c ≤ w ∧ w < 0xbebc5ab2 then rndF (-smallK S (-tV (extF x)))
  else if 0xbe400000 ≤ w ∧ w < 0xbea4cf5c then rndF (-ev (rowBody TT 16) (tV (extF x)))
  else if w = 0x80000000 then ExecFloat.Binary.ofNatBits 0xff800000 else nanV

private theorem rng {w a n : ℕ} (hw : w < 2 ^ 32) (ha : a < 2 ^ 32) (hn : a + n ≤ 2 ^ 32) :
    (BitVec.ofNat 32 w - BitVec.ofNat 32 a).toNat < (BitVec.ofNat 32 n).toNat ↔ a ≤ w ∧ w < a + n ∧ n < 2 ^ 32 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt ha]
  omega

theorem polyBody_eval (S : List ℕ) (t : Binary64) :
    (polyBody S).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons t .nil) =
      polyK t (S.getD 0 0) (S.drop 1) := by
  simp only [polyBody, polyK, Exp.evalP, Env.get, hornerIR_evalP]

theorem tBody_eval (d : Binary64) :
    tBody.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons d .nil) = tV d := rfl

private theorem and_abs (x : Binary32) : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat =
    ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  have hw := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hw' : ExecFloat.Binary.toNatBits x < 2 ^ 32 := hw
  rw [BitVec.toNat_and, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw']

private theorem word_eq (x : Binary32) {n : ℕ} (hn : n < 2 ^ 32) :
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = BitVec.ofNat 32 n ↔ ExecFloat.Binary.toNatBits x = n := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hn]

theorem w0IR_run (TL TT : List (BitVec 64)) (S Z : List ℕ) (name : String) (x : Binary32) :
    (⟨name, w0IR TL TT S Z⟩ : Fn1).run x = w0F TL TT S Z x := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hc : ∀ (nm : String) (B : Exp [.f64] .f64) {Γ : List Ty} (a : Exp Γ .f64) (ρ : Env Γ),
      (call1 nm B a).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        ev B (a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := fun _ _ _ _ _ => rfl
  have hl : ∀ {Γ : List Ty} (a : Exp Γ .f64) (ρ : Env Γ),
      (logC a).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        lg (a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := fun _ _ => rfl
  have r1 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 0x3e000001#32).toNat < (0x417fffff#32).toNat ↔
      0x3e000001 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000 :=
    (rng hw (a := 0x3e000001) (n := 0x417fffff) (by norm_num) (by norm_num)).trans (by omega)
  have r2 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 0xbea4cf5c#32).toNat < (0x178b56#32).toNat ↔
      0xbea4cf5c ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0xbebc5ab2 :=
    (rng hw (a := 0xbea4cf5c) (n := 0x178b56) (by norm_num) (by norm_num)).trans (by omega)
  have r3 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 0xbe000001#32).toNat < (0xa4cf5b#32).toNat ↔
      0xbe000001 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0xbea4cf5c :=
    (rng hw (a := 0xbe000001) (n := 0xa4cf5b) (by norm_num) (by norm_num)).trans (by omega)
  have r4 : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x7f800000#32 ↔ ExecFloat.Binary.toNatBits x = 0x7f800000 :=
    word_eq x (n := 0x7f800000) (by norm_num)
  unfold Fn1.run Exp.eval w0IR
  simp only [Exp.evalP, Env.get, hc, hl, decide_eq_true_eq, r1, r2, r3, r4, and_abs, w0F,
    show (0x3e000001#32 : BitVec 32).toNat = 0x3e000001 from rfl]
  have hp : ∀ (S : List ℕ) (t : Binary64), ev (polyBody S) t = polyK t (S.getD 0 0) (S.drop 1) := polyBody_eval
  have ht : ∀ d : Binary64, ev tBody d = tV d := fun _ => rfl
  simp only [hp, ht]
  rfl

theorem wm1IR_run (TM TT : List (BitVec 64)) (S : List ℕ) (name : String) (x : Binary32) :
    (⟨name, wm1IR TM TT S⟩ : Fn1).run x = wm1F TM TT S x := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hc : ∀ (nm : String) (B : Exp [.f64] .f64) {Γ : List Ty} (a : Exp Γ .f64) (ρ : Env Γ),
      (call1 nm B a).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        ev B (a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := fun _ _ _ _ _ => rfl
  have hl : ∀ {Γ : List Ty} (a : Exp Γ .f64) (ρ : Env Γ),
      (logC a).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        lg (a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := fun _ _ => rfl
  have r1 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 0x80000001#32).toNat < (0x3e3fffff#32).toNat ↔
      0x80000001 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0xbe400000 :=
    (rng hw (a := 0x80000001) (n := 0x3e3fffff) (by norm_num) (by norm_num)).trans (by omega)
  have r2 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 0xbea4cf5c#32).toNat < (0x178b56#32).toNat ↔
      0xbea4cf5c ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0xbebc5ab2 :=
    (rng hw (a := 0xbea4cf5c) (n := 0x178b56) (by norm_num) (by norm_num)).trans (by omega)
  have r3 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 0xbe400000#32).toNat < (0x64cf5c#32).toNat ↔
      0xbe400000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0xbea4cf5c :=
    (rng hw (a := 0xbe400000) (n := 0x64cf5c) (by norm_num) (by norm_num)).trans (by omega)
  have r4 : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x80000000#32 ↔ ExecFloat.Binary.toNatBits x = 0x80000000 :=
    word_eq x (n := 0x80000000) (by norm_num)
  unfold Fn1.run Exp.eval wm1IR
  simp only [Exp.evalP, Env.get, hc, hl, decide_eq_true_eq, r1, r2, r3, r4, wm1F]
  have hp : ∀ (S : List ℕ) (t : Binary64), ev (polyBody S) t = polyK t (S.getD 0 0) (S.drop 1) := polyBody_eval
  have ht : ∀ d : Binary64, ev tBody d = tV d := fun _ => rfl
  simp only [hp, ht]
  rfl

/-- **The rows' program is its model**, for a row inside the table. -/
theorem rowBody_eq {T : List (BitVec 64)} {off n : ℕ} (hT : T.length = 16 * n) (hn : n ≤ 1024)
    {z : Binary64} (h0 : 0x3fe0000000000000 ≤ ExecFloat.Binary.toNatBits z) (h1 : rowI z + off < n) :
    ev (rowBody T off) z = f64w w16 * rowK T (rowI z + off) z := by
  set r : BitVec 32 := ((bits64 z >>> 49).setWidth 32 - 8176#32 + BitVec.ofNat 32 off) <<< 4 with hr
  have hrn : r.toNat = 16 * (rowI z + off) := by
    unfold rowI at h1 ⊢
    have hw : ExecFloat.Binary.toNatBits z < 2 ^ 64 := (ExecFloat.Binary.toModel z).toNatBits_lt_two_pow
    rw [hr, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, word64_toNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      show (8176#32 : BitVec 32).toNat = 8176 from rfl, BitVec.toNat_ofNat]
    omega
  have htab : ∀ k, k < 15 → (T.getD ((r + BitVec.ofNat 32 k).toNat % T.length) 0).toNat =
      tw T (rowI z + off) k := by
    intro k hk
    unfold tw
    rw [BitVec.toNat_add, hrn, BitVec.toNat_ofNat, hT]
    congr 2
    rw [Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hg := fun v : Binary64 => hornerT_eval (fun w => ExecFloat.Binary.ofNatBits w)
    (Γ := [.f64, .u32, .f64]) (v# 0) (.cons v (.cons r (.cons z .nil)))
    (fun k => tabE T (v# 1) k) (fun k => tw T (rowI z + off) k)
    (fun k hk => by simp only [tabE, Exp.evalP, Env.get]; rw [htab k hk])
    ((List.range 10).map (· + 3)) (by intro k hk; simp at hk; omega)
  simp only [List.map_map, Function.comp_def] at hg
  unfold ev rowBody rowK polyK wW
  simp only [Exp.evalP, Env.get] at hg ⊢
  rw [← hr, hg]
  simp only [tabE, Exp.evalP, Env.get]
  rw [htab 0 (by norm_num), htab 1 (by norm_num), htab 2 (by norm_num)]

end Mathri.Special.Lambertw0
