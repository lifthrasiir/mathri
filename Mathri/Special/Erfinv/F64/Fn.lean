/-
The programs of `erfinv`, `erfcinv` and `ndtri`: the MathriIR terms, their models on the kernels
`cenK` and `tailK` (`Mathri.Special.Erfinv.F64.Kernel`), and that the terms compute the models.

* `cenIR`: `cenK`, a function of `t`;
* `tailIR`: `tailK (-log u)`, a function of `u`, with a call of a binary64 logarithm `L`;
* `erfinvIR`: `cenK x` for `|x| < 1/2`, else the tail of `1 - |x|` with the sign of `x`; `±∞` at
  `±1`, NaN beyond;
* `invIR`: the shell of `erfcinv` and `ndtri`, on `(0, c)` in three parts, with their poles at `0`
  and `c` and NaN elsewhere.
-/
module

public import Mathri.Special.Erfinv.F64.Kernel
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Special.Erfinv

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalP)

/-! ## The terms -/

/-- The word `k` of the row that starts at `r`. -/
def tabE (T : List (BitVec 64)) {Γ : List Ty} (r : Exp Γ .u32) (k : ℕ) : Exp Γ .f64 :=
  .ofBits64 (.table "" T (.iadd r (.word (BitVec.ofNat 32 k))))

/-- Horner's scheme on terms. -/
def hornerT {Γ : List Ty} (v : Exp Γ .f64) : List (Exp Γ .f64) → Exp Γ .f64
  | [] => .f64 0
  | [c] => c
  | c :: d :: cs => .add64 c (.mul64 v (hornerT v (d :: cs)))

theorem hornerT_eval (pool : Nat → Binary32) {Γ : List Ty} (v : Exp Γ .f64) (ρ : Env Γ)
    (g : ℕ → Exp Γ .f64) (w : ℕ → ℕ) (h : ∀ k, k < 15 → (g k).evalP pool ρ = f64w (w k)) :
    ∀ l : List ℕ, (∀ k ∈ l, k < 15) →
      (hornerT v (l.map g)).evalP pool ρ = hornerM .nearest (v.evalP pool ρ) (l.map w)
  | [], _ => rfl
  | [k], hl => h k (hl k (by simp))
  | k :: k' :: l, hl => by
    have ih := hornerT_eval pool v ρ g w h (k' :: l) (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons] at ih ⊢
    simp only [hornerT, hornerM, Exp.evalP, ih, h k (hl k (by simp))]
    rfl

/-- `erf⁻¹ t`, `|t| ≤ 1/2`. -/
def cenBody (Z : List ℕ) : Exp [.f64] .f64 :=
  .let_ "" (.sub64 (.mul64 (v# 0) (v# 0)) (.f64 0x3fc0000000000000))
    (.mul64 (v# 1) (.add64 (.f64 (Z.getD 0 0)) (.mul64 (v# 0) (hornerIR (v# 0) (Z.drop 1)))))

def cenIR (Z : List ℕ) {Γ : List Ty} (t : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) "erfinv_center" .dontCare (cenBody Z) (.tcons t .tnil)

/-- `erfc⁻¹ u`, `0 < u ≤ 1/2`. -/
def tailBody (T : List (BitVec 64)) (L : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .let_ "s" (.neg64 (.call (ps := [.f64]) "erfinv_log" .dontCare L (.tcons (v# 0) .tnil))) <|
  -- [s, u]
  .let_ "r" (.shl (.isub (.trunc (.shr (.bits64 (v# 0)) 49)) (.word 8176#32)) 4) <|
  -- [r, s, u]
  .let_ "v" (.sub64 (.mul64 (v# 1) (tabE T (v# 0) 0)) (tabE T (v# 0) 1)) <|
  -- [v, r, s, u]
  .add64 (tabE T (v# 1) 2) (.mul64 (v# 0)
    (hornerT (v# 0) ((List.range 12).map fun k => tabE T (v# 1) (k + 3))))

def tailIR (T : List (BitVec 64)) (L : Exp [.f64] .f64) {Γ : List Ty} (u : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) "erfinv_tail" .dontCare (tailBody T L) (.tcons u .tnil)

/-- NaN, raising invalid (on a NaN nothing). -/
def nanIR {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .f64 := .flag .invalid x (.ofBits64 (.word (BitVec.ofNat 64 wNaN64)))

/-- `erfinv`. -/
def erfinvBody (T : List (BitVec 64)) (Z : List ℕ) (L : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .let_ "a" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) <|
  -- [a, x]
  .ite (.ult (v# 0) (.word 0x3fe0000000000000#64)) (cenIR Z (v# 1)) <|
  .ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.ofBits64 (.xor (.bits64 (tailIR T L (.sub64 (.f64 wOne64) (.ofBits64 (v# 0)))))
      (.and (.bits64 (v# 1)) (.word wSgn64)))) <|
  .ite (.eq (v# 0) (.word 0x3ff0000000000000#64))
    (.flag .divByZero (.sub64 (.f64 wOne64) (.ofBits64 (v# 0)))
      (.ofBits64 (.xor (.word 0x7ff0000000000000#64) (.and (.bits64 (v# 1)) (.word wSgn64)))))
    (nanIR (v# 1))

/-- The shell of `erfcinv` and `ndtri`: `tl` below the word `a` (`z` at `±0`), `mid` up to `b`,
`tr` below `c`, `o` at `c`, NaN elsewhere. The parts are terms of `x`. -/
def invIR (a b c z o : ℕ) (tl mid tr : Exp [.u64, .f64] .f64) : Exp [.f64] .f64 :=
  .let_ "" (.bits64 (v# 0)) <|
  .ite (.ult (v# 0) (.word (BitVec.ofNat 64 a)))
    (.ite (.eq (v# 0) (.word 0#64)) (.flag .divByZero (v# 1) (.ofBits64 (.word (BitVec.ofNat 64 z)))) tl) <|
  .ite (.ult (v# 0) (.word (BitVec.ofNat 64 (b + 1)))) mid <|
  .ite (.ult (v# 0) (.word (BitVec.ofNat 64 c))) tr <|
  .ite (.eq (v# 0) (.word (BitVec.ofNat 64 c)))
    (.flag .divByZero (.sub64 (v# 1) (v# 1)) (.ofBits64 (.word (BitVec.ofNat 64 o)))) <|
  .ite (.eq (v# 0) (.word wSgn64)) (.flag .divByZero (v# 1) (.ofBits64 (.word (BitVec.ofNat 64 z)))) (nanIR (v# 1))

/-! ## The models -/

/-- The value of `tailBody`. -/
def tailF (T : List (BitVec 64)) (L : Exp [.f64] .f64) (u : Binary64) : Binary64 :=
  (tailBody T L).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons u .nil)

/-- The model of `erfinv`. -/
def erfinvF (T : List (BitVec 64)) (Z : List ℕ) (L : Exp [.f64] .f64) (x : Binary64) : Binary64 :=
  if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fe0000000000000 then cenK Z x
  else if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 then
    a64Sgn (tailF T L (f64w wOne64 - d64 (absW x).toNat)) x
  else if ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x3ff0000000000000 then
    ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64 ^^^ (bits64 x &&& wSgn64)).toNat
  else d64 wNaN64

/-- The model of `invIR`. -/
def invF (a b c z o : ℕ) (tl mid tr : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  let w := ExecFloat.Binary.toNatBits x
  if w < a then if w = 0 then d64 z else tl x
  else if w < b + 1 then mid x
  else if w < c then tr x
  else if w = c then d64 o
  else if w = 2 ^ 63 then d64 z else d64 wNaN64

theorem cenBody_eval (Z : List ℕ) (pool : Nat → Binary32) (t : Binary64) :
    (cenBody Z).evalP pool (.cons t .nil) = cenK Z t := by
  simp only [cenBody, cenK, polyK, Exp.evalP, Env.get, hornerIR_evalP]

theorem erfinvBody_eval (T : List (BitVec 64)) (Z : List ℕ) (L : Exp [.f64] .f64) (x : Binary64) :
    (erfinvBody T Z L).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      erfinvF T Z L x := by
  have hc : ∀ {Γ : List Ty} (t : Exp Γ .f64) (ρ : Env Γ),
      (cenIR Z t).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        cenK Z (t.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) :=
    fun t ρ => cenBody_eval Z _ _
  have ht : ∀ {Γ : List Ty} (t : Exp Γ .f64) (ρ : Env Γ),
      (tailIR T L t).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        tailF T L (t.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := fun t ρ => rfl
  have hw := sp64_absW x
  have he : (bits64 x &&& 0x7fffffffffffffff#64 = 0x3ff0000000000000#64) ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x3ff0000000000000 := by
    rw [← BitVec.toNat_inj, hw]; rfl
  simp only [erfinvBody, nanIR, Exp.evalP, Env.get, hc, ht, decide_eq_true_eq, erfinvF, a64Sgn]
  simp only [he, hw]
  rfl

theorem invIR_eval {a b c z o : ℕ} (ha : a < 2 ^ 64) (hb : b + 1 < 2 ^ 64) (hc : c < 2 ^ 64)
    (hz : z < 2 ^ 64) (ho : o < 2 ^ 64)
    {tl mid tr : Exp [.u64, .f64] .f64} {tl' mid' tr' : Binary64 → Binary64}
    (h1 : ∀ w x, tl.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons x .nil)) = tl' x)
    (h2 : ∀ w x, mid.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons x .nil)) = mid' x)
    (h3 : ∀ w x, tr.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons x .nil)) = tr' x)
    (x : Binary64) :
    (invIR a b c z o tl mid tr).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      invF a b c z o tl' mid' tr' x := by
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x :=
    word64_toNat x
  have he : ∀ n, n < 2 ^ 64 → ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = BitVec.ofNat 64 n) ↔
      ExecFloat.Binary.toNatBits x = n) := fun n hn => by
    rw [← BitVec.toNat_inj, hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have he0 := he 0 (by norm_num)
  have he1 := he (2 ^ 63) (by norm_num)
  have hs : wSgn64 = BitVec.ofNat 64 (2 ^ 63) := rfl
  simp only [invIR, nanIR, Exp.evalP, Env.get, decide_eq_true_eq, invF, h1, h2, h3, hw, hs,
    he c hc, he1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hz,
    Nat.mod_eq_of_lt ho]
  simp only [he0]
  rfl

/-- **The tail's program is its model**, for an `s` whose row is one of the 88. -/
theorem tailF_eq {T : List (BitVec 64)} (hT : T.length = 2048) {L : Exp [.f64] .f64}
    {Lf : Binary64 → Binary64}
    (hL : ∀ u, L.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons u .nil) = Lf u) (u : Binary64)
    (h0 : 3 ≤ rowI (-Lf u)) (h1 : rowI (-Lf u) < 88) : tailF T L u = tailK T (-Lf u) := by
  set s := -Lf u with hs
  set r : BitVec 32 := ((bits64 s >>> 49).setWidth 32 - 8176#32) <<< 4 with hr
  have hrn : r.toNat = 16 * rowI s := by
    unfold rowI at h0 h1 ⊢
    have hw := toNatBits_lt64 s
    rw [hr, BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      word64_toNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      show (8176#32 : BitVec 32).toNat = 8176 from rfl]
    omega
  have htab : ∀ k, k < 15 → (T.getD ((r + BitVec.ofNat 32 k).toNat % T.length) 0).toNat =
      tw T (rowI s) k := by
    intro k hk
    unfold tw
    rw [BitVec.toNat_add, hrn, BitVec.toNat_ofNat, hT]
    congr 2; omega
  unfold tailF tailK tailR rowW polyK tailBody
  have hcall : ∀ (ρ : Env [.f64]), (Exp.call (ps := [.f64]) "erfinv_log" .dontCare L
      (.tcons (v# 0) .tnil) : Exp [.f64] .f64).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        Lf (ρ.get .zero) := fun ρ => hL _
  have hg := fun v : Binary64 => hornerT_eval (fun w => ExecFloat.Binary.ofNatBits w)
    (Γ := [.f64, .u32, .f64, .f64]) (v# 0) (.cons v (.cons r (.cons s (.cons u .nil))))
    (fun k => tabE T (v# 1) k) (fun k => tw T (rowI s) k)
    (fun k hk => by simp only [tabE, Exp.evalP, Env.get]; rw [htab k hk])
    ((List.range 12).map (· + 3)) (by intro k hk; simp at hk; omega)
  simp only [List.map_map, Function.comp_def] at hg
  generalize (Exp.call (ps := [.f64]) "erfinv_log" .dontCare L
      (.tcons (v# 0) .tnil) : Exp [.f64] .f64) = K at hcall ⊢
  simp only [Exp.evalP, hcall, Env.get] at hg ⊢
  rw [← hs, ← hr, hg]
  simp only [tabE, Exp.evalP, Env.get]
  rw [htab 0 (by norm_num), htab 1 (by norm_num), htab 2 (by norm_num)]

end Mathri.Special.Erfinv
