/-
MathriIR programs of the double-double kernels of the fast paths of the correctly rounded binary64
`lgamma` and `tgamma` (`Mathri.Lgamma.F64.CR.FastKer`, `FastDD`), each a C function, and their
values. A double-double is the pair of the two parts (`pr`).

The cell of a table is read column by column (`col`); `nf`: without FMA, the functions named
`…_nofma`.
-/
module

public import Mathri.Lgamma.F64.CR.FastKer
public import Mathri.Pow.F64.Ops
import Mathri.F64.Bits
import Mathri.F64.Abs
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow Mathri.IR FloatLib.Floats
open Mathri.Lgamma.F64.CR.FastData

-- one simp set for all kernels
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

/-- A double-double as a value of the program. -/
def pr (p : Binary64 × Binary64) : Binary64 × Binary64 × Unit := (p.1, p.2, ())

/-- The C name of the FMA-free function. -/
def nm (nf : Bool) (s : String) : String := if nf then s ++ "_nofma" else s

/-- The column `j` of a table of rows of words, `64` rows. -/
def col (T : List (List Nat)) (j : Nat) : List (BitVec 64) :=
  (List.range 64).map fun i => BitVec.ofNat 64 ((T.getD i []).getD j 0)

/-- A table of words. -/
def words (ws : List Nat) : List (BitVec 64) := ws.map (BitVec.ofNat 64)

/-- Words below `2^64`. -/
def small64 (ws : List Nat) : Bool := ws.all fun w => decide (w < 2 ^ 64)

theorem getD_small {ws : List Nat} (h : small64 ws = true) (i : Nat) : ws.getD i 0 < 2 ^ 64 := by
  rw [List.getD_eq_getElem?_getD]
  rcases hw : ws[i]? with _ | w
  · norm_num
  · have := List.all_eq_true.1 h w (List.mem_of_getElem? hw)
    simpa using this

/-- An entry of a table of words. -/
theorem words_get {ws : List Nat} (h : small64 ws = true) {i : Nat} (hi : i < ws.length) :
    ((words ws).getD i 0).toNat = ws.getD i 0 := by
  have e : (words ws).getD i 0 = BitVec.ofNat 64 (ws.getD i 0) := by
    unfold words
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi]
    rfl
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (getD_small h i)]

theorem words_length (ws : List Nat) : (words ws).length = ws.length := List.length_map _

/-- An entry of a column. -/
theorem col_get {T : List (List Nat)} (h : T.all small64 = true) (j : Nat) {i : Nat}
    (hi : i < 64) : ((col T j).getD i 0).toNat = (T.getD i []).getD j 0 := by
  have e : (col T j).getD i 0 = BitVec.ofNat 64 ((T.getD i []).getD j 0) := by
    unfold col
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    rfl
  have s : small64 (T.getD i []) = true := by
    rw [List.getD_eq_getElem?_getD]
    rcases hr : T[i]? with _ | r
    · rfl
    · exact List.all_eq_true.1 h r (List.mem_of_getElem? hr)
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (getD_small s j)]

theorem col_length (T : List (List Nat)) (j : Nat) : (col T j).length = 64 := by
  unfold col; rw [List.length_map, List.length_range]

/-- `.f64 w` and `.ofBits64` of a table entry read `fw`. -/
theorem fw_def (w : Nat) : (ExecFloat.Binary.ofNatBits w : Binary64) = fw w := rfl

/-! ## Evaluation, one node at a time

`Exp.evalP`'s equations applied to a whole program make the kernel reduce it at every step; these
lemmas are each proved once. -/

section
variable (pool : Nat → Binary32) {Γ : List Ty}

theorem ev_var {t : Ty} (v : Var Γ t) (ρ : Env Γ) : (Exp.var v).evalP pool ρ = ρ.get v := by
  simp only [Exp.evalP]

theorem get0 {t : Ty} (v : t.denote) (ρ : Env Γ) : (Env.cons v ρ).get .zero = v := by
  simp only [Env.get]

theorem getS {s t : Ty} (w : s.denote) (ρ : Env Γ) (v : Var Γ t) :
    (Env.cons w ρ).get (.succ v) = ρ.get v := by simp only [Env.get]

theorem ev_f64 (w : ℕ) (ρ : Env Γ) : (Exp.f64 w).evalP pool ρ = fw w := by
  simp only [Exp.evalP]; rfl

theorem ev_word {n : ℕ} (w : BitVec n) (ρ : Env Γ) : (Exp.word w).evalP pool ρ = w := by
  simp only [Exp.evalP]

theorem ev_bconst (b : Bool) (ρ : Env Γ) : (Exp.bconst b).evalP pool ρ = b := by
  simp only [Exp.evalP]

theorem ev_neg (a : Exp Γ .f64) (ρ : Env Γ) :
    (Exp.neg64 a).evalP pool ρ = -(a.evalP pool ρ : Binary64) := by simp only [Exp.evalP]

theorem ev_add (a b : Exp Γ .f64) (ρ : Env Γ) :
    (Exp.add64 a b).evalP pool ρ = (a.evalP pool ρ : Binary64) + b.evalP pool ρ := by
  simp only [Exp.evalP]

theorem ev_sub (a b : Exp Γ .f64) (ρ : Env Γ) :
    (Exp.sub64 a b).evalP pool ρ = (a.evalP pool ρ : Binary64) - b.evalP pool ρ := by
  simp only [Exp.evalP]

theorem ev_mul (a b : Exp Γ .f64) (ρ : Env Γ) :
    (Exp.mul64 a b).evalP pool ρ = (a.evalP pool ρ : Binary64) * b.evalP pool ρ := by
  simp only [Exp.evalP]

theorem ev_div (a b : Exp Γ .f64) (ρ : Env Γ) :
    (Exp.div64 a b).evalP pool ρ = (a.evalP pool ρ : Binary64) / b.evalP pool ρ := by
  simp only [Exp.evalP]

theorem ev_bits (a : Exp Γ .f64) (ρ : Env Γ) : (Exp.bits64 a).evalP pool ρ =
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (a.evalP pool ρ : Binary64)) := by
  simp only [Exp.evalP]

theorem ev_ofBits (a : Exp Γ .u64) (ρ : Env Γ) :
    (Exp.ofBits64 a).evalP pool ρ = fw (a.evalP pool ρ : BitVec 64).toNat := by
  simp only [Exp.evalP]; rfl

theorem ev_and {n : ℕ} (a b : Exp Γ (.bv n)) (ρ : Env Γ) : (Exp.and a b).evalP pool ρ =
    (a.evalP pool ρ : BitVec n) &&& (b.evalP pool ρ : BitVec n) := by simp only [Exp.evalP]

theorem ev_iadd {n : ℕ} (a b : Exp Γ (.bv n)) (ρ : Env Γ) : (Exp.iadd a b).evalP pool ρ =
    (a.evalP pool ρ : BitVec n) + (b.evalP pool ρ : BitVec n) := by simp only [Exp.evalP]

theorem ev_isub {n : ℕ} (a b : Exp Γ (.bv n)) (ρ : Env Γ) : (Exp.isub a b).evalP pool ρ =
    (a.evalP pool ρ : BitVec n) - (b.evalP pool ρ : BitVec n) := by simp only [Exp.evalP]

theorem ev_shl {n : ℕ} (a : Exp Γ (.bv n)) (s : ℕ) (ρ : Env Γ) :
    (Exp.shl a s).evalP pool ρ = (a.evalP pool ρ : BitVec n) <<< s := by simp only [Exp.evalP]

theorem ev_shr {n : ℕ} (a : Exp Γ (.bv n)) (s : ℕ) (ρ : Env Γ) :
    (Exp.shr a s).evalP pool ρ = (a.evalP pool ρ : BitVec n) >>> s := by simp only [Exp.evalP]

theorem ev_trunc (a : Exp Γ .u64) (ρ : Env Γ) :
    (Exp.trunc a).evalP pool ρ = (a.evalP pool ρ : BitVec 64).setWidth 32 := by
  simp only [Exp.evalP]

theorem ev_table {n : ℕ} {nm : String} (ws : List (BitVec n)) (i : Exp Γ .u32) (ρ : Env Γ) :
    (Exp.table nm ws i).evalP pool ρ = ws.getD ((i.evalP pool ρ : BitVec 32).toNat % ws.length) 0 := by
  simp only [Exp.evalP]

theorem ev_lt (a b : Exp Γ .f64) (ρ : Env Γ) : (Exp.lt64 a b).evalP pool ρ =
    decide ((a.evalP pool ρ : Binary64) < b.evalP pool ρ) := by simp only [Exp.evalP]

theorem ev_ult {n : ℕ} (a b : Exp Γ (.bv n)) (ρ : Env Γ) : (Exp.ult a b).evalP pool ρ =
    decide ((a.evalP pool ρ : BitVec n).toNat < (b.evalP pool ρ : BitVec n).toNat) := by
  simp only [Exp.evalP]

theorem ev_eq {n : ℕ} (a b : Exp Γ (.bv n)) (ρ : Env Γ) : (Exp.eq a b).evalP pool ρ =
    decide ((a.evalP pool ρ : BitVec n) = b.evalP pool ρ) := by simp only [Exp.evalP]

theorem ev_expect (c : Exp Γ .bool) (v : Bool) (ρ : Env Γ) :
    (Exp.expect c v).evalP pool ρ = c.evalP pool ρ := by simp only [Exp.evalP]

theorem ev_ite {t : Ty} (c : Exp Γ .bool) (a b : Exp Γ t) (ρ : Env Γ) :
    (Exp.ite c a b).evalP pool ρ =
      if c.evalP pool ρ then a.evalP pool ρ else b.evalP pool ρ := by simp only [Exp.evalP]

theorem ev_let {s t : Ty} {nm : String} (e : Exp Γ s) (b : Exp (s :: Γ) t) (ρ : Env Γ) :
    (Exp.let_ nm e b).evalP pool ρ = b.evalP pool (.cons (e.evalP pool ρ) ρ) := by
  simp only [Exp.evalP]

theorem ev_note {t : Ty} (n : Note) (e : Exp Γ t) (ρ : Env Γ) :
    (Exp.note n e).evalP pool ρ = e.evalP pool ρ := by simp only [Exp.evalP]

theorem ev_un2 {t : Ty} {ns : List String} (e : Exp Γ (.tup [.f64, .f64]))
    (b : Exp (.f64 :: .f64 :: Γ) t) (ρ : Env Γ) : (Exp.unpack (ts := [.f64, .f64]) e b ns).evalP
        pool ρ =
      b.evalP pool (.cons (e.evalP pool ρ).2.1 (.cons (e.evalP pool ρ).1 ρ)) := by
  simp only [Exp.evalP]
  rfl

theorem ev_un3 {t : Ty} {ns : List String} (e : Exp Γ (.tup [.f64, .f64, .f64]))
    (b : Exp (.f64 :: .f64 :: .f64 :: Γ) t) (ρ : Env Γ) :
    (Exp.unpack (ts := [.f64, .f64, .f64]) e b ns).evalP pool ρ =
      b.evalP pool (.cons (e.evalP pool ρ).2.2.1 (.cons (e.evalP pool ρ).2.1
        (.cons (e.evalP pool ρ).1 ρ))) := by
  simp only [Exp.evalP]
  rfl

theorem ev_tcons {t : Ty} {ts : List Ty} (a : Exp Γ t) (b : Exp Γ (.tup ts)) (ρ : Env Γ) :
    (Exp.tcons a b).evalP pool ρ = (a.evalP pool ρ, b.evalP pool ρ) := by simp only [Exp.evalP]

theorem ev_call1 {t : Ty} {ps' : List String} (n : String) (h : Inline) (body : Exp [.f64] t) (a :
    Exp Γ .f64)
    (ρ : Env Γ) : (Exp.call (ps := [.f64]) n h body (.tcons a .tnil) ps').evalP pool ρ =
      body.evalP pool (.cons (a.evalP pool ρ) .nil) := by
  simp only [Exp.evalP, Env.pushT]
  rfl

theorem ev_call2 {t : Ty} {ps' : List String} (n : String) (h : Inline) (body : Exp [.f64, .f64] t)
    (a b : Exp Γ .f64) (ρ : Env Γ) :
    (Exp.call (ps := [.f64, .f64]) n h body (.tcons a (.tcons b .tnil)) ps').evalP pool ρ =
      body.evalP pool (.cons (b.evalP pool ρ) (.cons (a.evalP pool ρ) .nil)) := by
  simp only [Exp.evalP, Env.pushT]
  rfl

theorem ev_call3 {t : Ty} {ps' : List String} (n : String) (h : Inline) (body : Exp [.f64, .f64,
    .f64] t)
    (a b c : Exp Γ .f64) (ρ : Env Γ) :
    (Exp.call (ps := [.f64, .f64, .f64]) n h body (.tcons a (.tcons b (.tcons c .tnil))) ps').evalP
      pool ρ = body.evalP pool
        (.cons (c.evalP pool ρ) (.cons (b.evalP pool ρ) (.cons (a.evalP pool ρ) .nil))) := by
  simp only [Exp.evalP, Env.pushT]
  rfl

theorem ev_call4 {t : Ty} {ps' : List String} (n : String) (h : Inline) (body : Exp [.f64, .f64,
    .f64, .f64] t)
    (a b c d : Exp Γ .f64) (ρ : Env Γ) :
    (Exp.call (ps := [.f64, .f64, .f64, .f64]) n h body
      (.tcons a (.tcons b (.tcons c (.tcons d .tnil)))) ps').evalP pool ρ = body.evalP pool
        (.cons (d.evalP pool ρ) (.cons (c.evalP pool ρ) (.cons (b.evalP pool ρ)
          (.cons (a.evalP pool ρ) .nil)))) := by
  simp only [Exp.evalP, Env.pushT]
  rfl

theorem ev_callC {t : Ty} {ps' : List String} (n : String) (h : Inline) (body : Exp [.u32, .f64] t)
    (a : Exp Γ .f64)
    (i : Exp Γ .u32) (ρ : Env Γ) :
    (Exp.call (ps := [.f64, .u32]) n h body (.tcons a (.tcons i .tnil)) ps').evalP pool ρ =
      body.evalP pool (.cons (i.evalP pool ρ) (.cons (a.evalP pool ρ) .nil)) := by
  simp only [Exp.evalP, Env.pushT]
  rfl

theorem ev_tnil (ρ : Env Γ) : (Exp.tnil : Exp Γ (.tup [])).evalP pool ρ = () := by
  simp only [Exp.evalP]

end

/-- `|a|`: the sign bit cleared. -/
def absD {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.and (.bits64 a) (.word 0x7fffffffffffffff#64))

theorem absD_eval {Γ : List Ty} (a : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (absD a).evalP pool ρ = ExecFloat.Binary.abs (a.evalP pool ρ) := by
  simp only [absD, Exp.evalP]
  rw [word64_abs_toNat, ← abs_eq_word]

/-- A pair of doubles. -/
abbrev ddT : Ty := .tup [.f64, .f64]

theorem pdMAIR_nofail (nf : Bool) {Γ : List Ty} (a b c : Exp Γ .f64) :
    (pdMAIR nf a b c).hasFail = (a.hasFail || b.hasFail || c.hasFail) := by
  cases nf <;> simp [pdMAIR, Exp.hasFail]

theorem pdTPIR_nofail (nf : Bool) {Γ : List Ty} (a b p : Exp Γ .f64) :
    (pdTPIR nf a b p).hasFail = (a.hasFail || b.hasFail || p.hasFail) := by
  cases nf <;> simp [pdTPIR, Exp.hasFail, Mathri.F64.dkPCall, Mathri.F64.dkPIR, Bool.or_assoc]

/-- `f2s`. -/
def f2sB : Exp [.f64, .f64] ddT :=
  .note (.rem "Fast2Sum (|a| >= |b|): s + e = a + b exactly.") <|
  .let_ "s" (.add64 (v# 1) (v# 0)) <|
  .tcons ((v# 0)) (.tcons (.sub64 (v# 1) (.sub64 (v# 0) (v# 2))) .tnil)

def f2sIR {Γ : List Ty} (a b : Exp Γ .f64) : Exp Γ ddT :=
  .call (ps := [.f64, .f64]) (params := ["a", "b"]) "gam64_f2s" .hot (f2sB) (.tcons (a) (.tcons (b)
      (.tnil)))

theorem f2sIR_eval {Γ : List Ty} (a b : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (f2sIR a b).evalP pool ρ = pr (f2s (a.evalP pool ρ) (b.evalP pool ρ)) := by
  unfold f2sIR
  rw [ev_call2]
  generalize a.evalP pool ρ = va
  generalize b.evalP pool ρ = vb
  unfold f2sB f2s
  try dsimp only [List.reverseAux]
  simp only [ev_var, get0, getS, ev_f64, ev_word, ev_neg, ev_add, ev_sub, ev_mul, ev_div, ev_bits,
      ev_ofBits, ev_and, ev_iadd, ev_shr, ev_trunc, ev_table, ev_lt, ev_let, ev_note, ev_un2,
          ev_tcons,
      ev_tnil, pr, Prod.mk.eta]

theorem f2sB_nofail : (f2sB).hasFail = false := by
  simp [f2sB, Exp.hasFail, pdMAIR_nofail, pdTPIR_nofail]

theorem f2sIR_nofail {Γ : List Ty} (a b : Exp Γ .f64) :
    (f2sIR a b).hasFail = (a.hasFail || b.hasFail) := by
  simp [f2sIR, Exp.hasFail, f2sB_nofail, Bool.or_assoc]

/-- `t2s`. -/
def t2sB : Exp [.f64, .f64] ddT :=
  .note (.rem "TwoSum: s + e = a + b exactly, for any a, b.") <|
  .let_ "s" (.add64 (v# 1) (v# 0)) <|
  .let_ "bb" (.sub64 (v# 0) (v# 2)) <|
  .tcons ((v# 1)) (.tcons (.add64 (.sub64 (v# 3) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 2) (v# 0)))
      .tnil)

def t2sIR {Γ : List Ty} (a b : Exp Γ .f64) : Exp Γ ddT :=
  .call (ps := [.f64, .f64]) (params := ["a", "b"]) "gam64_t2s" .hot (t2sB) (.tcons (a) (.tcons (b)
      (.tnil)))

theorem t2sIR_eval {Γ : List Ty} (a b : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (t2sIR a b).evalP pool ρ = pr (t2s (a.evalP pool ρ) (b.evalP pool ρ)) := by
  unfold t2sIR
  rw [ev_call2]
  generalize a.evalP pool ρ = va
  generalize b.evalP pool ρ = vb
  unfold t2sB t2s
  try dsimp only [List.reverseAux]
  simp only [ev_var, get0, getS, ev_f64, ev_word, ev_neg, ev_add, ev_sub, ev_mul, ev_div, ev_bits,
      ev_ofBits, ev_and, ev_iadd, ev_shr, ev_trunc, ev_table, ev_lt, ev_let, ev_note, ev_un2,
          ev_tcons,
      ev_tnil, pr, Prod.mk.eta]

theorem t2sB_nofail : (t2sB).hasFail = false := by
  simp [t2sB, Exp.hasFail, pdMAIR_nofail, pdTPIR_nofail]

theorem t2sIR_nofail {Γ : List Ty} (a b : Exp Γ .f64) :
    (t2sIR a b).hasFail = (a.hasFail || b.hasFail) := by
  simp [t2sIR, Exp.hasFail, t2sB_nofail, Bool.or_assoc]

/-- `ddMulD`. -/
def ddMulDB (nf : Bool) : Exp [.f64, .f64, .f64] ddT :=
  .note (.rem "Double-double (h, l) times the double b.") <|
  .let_ "p" (.mul64 (v# 2) (v# 0)) <|
  f2sIR (v# 0) (pdMAIR nf (v# 2) (v# 1) (pdTPIR nf (v# 3) (v# 1) (v# 0)))

def ddMulDIR (nf : Bool) {Γ : List Ty} (h l b : Exp Γ .f64) : Exp Γ ddT :=
  .call (ps := [.f64, .f64, .f64]) (params := ["h", "l", "b"]) (nm nf "gam64_ddmuld") .hot (ddMulDB
      nf) (.tcons (h) (.tcons
      (l) (.tcons (b) (.tnil))))

theorem ddMulDIR_eval (nf : Bool) {Γ : List Ty} (h l b : Exp Γ .f64) (pool : Nat → Binary32) (ρ :
    Env Γ) :
    (ddMulDIR nf h l b).evalP pool ρ = pr (ddMulD nf ((h.evalP pool ρ), (l.evalP pool ρ)) (b.evalP
        pool ρ)) := by
  unfold ddMulDIR
  rw [ev_call3]
  generalize h.evalP pool ρ = vh
  generalize l.evalP pool ρ = vl
  generalize b.evalP pool ρ = vb
  unfold ddMulDB ddMulD
  try dsimp only [List.reverseAux]
  simp only [ev_var, get0, getS, ev_f64, ev_word, ev_neg, ev_add, ev_sub, ev_mul, ev_div, ev_bits,
      ev_ofBits, ev_and, ev_iadd, ev_shr, ev_trunc, ev_table, ev_lt, ev_let, ev_note, ev_un2,
          ev_tcons,
      ev_tnil, pr, Prod.mk.eta, f2sIR_eval, pdMAIR_eval, pdTPIR_eval]

theorem ddMulDB_nofail (nf : Bool) : (ddMulDB nf).hasFail = false := by
  cases nf <;> simp [ddMulDB, Exp.hasFail, pdMAIR_nofail, pdTPIR_nofail, f2sIR_nofail]

theorem ddMulDIR_nofail (nf : Bool) {Γ : List Ty} (h l b : Exp Γ .f64) :
    (ddMulDIR nf h l b).hasFail = (h.hasFail || l.hasFail || b.hasFail) := by
  simp [ddMulDIR, Exp.hasFail, ddMulDB_nofail, Bool.or_assoc]

/-- `ddMul`. -/
def ddMulB (nf : Bool) : Exp [.f64, .f64, .f64, .f64] ddT :=
  .note (.rem "Product of the double-doubles (ah, al) and (bh, bl).") <|
  .let_ "p" (.mul64 (v# 3) (v# 1)) <|
  f2sIR (v# 0) (.add64 (pdTPIR nf (v# 4) (v# 2) (v# 0)) (pdMAIR nf (v# 4) (v# 1) (.mul64 (v# 3)
      (v# 2))))

def ddMulIR (nf : Bool) {Γ : List Ty} (ah al bh bl : Exp Γ .f64) : Exp Γ ddT :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["ah", "al", "bh", "bl"]) (nm nf "gam64_ddmul")
      .hot (ddMulB nf) (.tcons (ah)
      (.tcons (al) (.tcons (bh) (.tcons (bl) (.tnil)))))

theorem ddMulIR_eval (nf : Bool) {Γ : List Ty} (ah al bh bl : Exp Γ .f64) (pool : Nat → Binary32)
    (ρ : Env Γ) :
    (ddMulIR nf ah al bh bl).evalP pool ρ = pr (ddMul nf ((ah.evalP pool ρ), (al.evalP pool ρ))
        ((bh.evalP pool ρ), (bl.evalP pool ρ))) := by
  unfold ddMulIR
  rw [ev_call4]
  generalize ah.evalP pool ρ = vah
  generalize al.evalP pool ρ = val
  generalize bh.evalP pool ρ = vbh
  generalize bl.evalP pool ρ = vbl
  unfold ddMulB ddMul
  try dsimp only [List.reverseAux]
  simp only [ev_var, get0, getS, ev_f64, ev_word, ev_neg, ev_add, ev_sub, ev_mul, ev_div, ev_bits,
      ev_ofBits, ev_and, ev_iadd, ev_shr, ev_trunc, ev_table, ev_lt, ev_let, ev_note, ev_un2,
          ev_tcons,
      ev_tnil, pr, Prod.mk.eta, f2sIR_eval, pdMAIR_eval, pdTPIR_eval]

theorem ddMulB_nofail (nf : Bool) : (ddMulB nf).hasFail = false := by
  cases nf <;> simp [ddMulB, Exp.hasFail, pdMAIR_nofail, pdTPIR_nofail, f2sIR_nofail]

theorem ddMulIR_nofail (nf : Bool) {Γ : List Ty} (ah al bh bl : Exp Γ .f64) :
    (ddMulIR nf ah al bh bl).hasFail = (ah.hasFail || al.hasFail || bh.hasFail || bl.hasFail) := by
  simp [ddMulIR, Exp.hasFail, ddMulB_nofail, Bool.or_assoc]

/-- `ddAdd`. -/
def ddAddB : Exp [.f64, .f64, .f64, .f64] ddT :=
  .note (.rem "Sum of the double-doubles (ah, al) and (bh, bl).") <|
  .unpack (names := ["s", "e"]) (t2sIR (v# 3) (v# 1)) <|
  f2sIR (v# 1) (.add64 (v# 0) (.add64 (v# 4) (v# 2)))

def ddAddIR {Γ : List Ty} (ah al bh bl : Exp Γ .f64) : Exp Γ ddT :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["ah", "al", "bh", "bl"]) "gam64_ddadd" .hot
      (ddAddB) (.tcons (ah) (.tcons (al)
      (.tcons (bh) (.tcons (bl) (.tnil)))))

theorem ddAddIR_eval {Γ : List Ty} (ah al bh bl : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (ddAddIR ah al bh bl).evalP pool ρ = pr (ddAdd ((ah.evalP pool ρ), (al.evalP pool ρ))
        ((bh.evalP pool ρ), (bl.evalP pool ρ))) := by
  unfold ddAddIR
  rw [ev_call4]
  generalize ah.evalP pool ρ = vah
  generalize al.evalP pool ρ = val
  generalize bh.evalP pool ρ = vbh
  generalize bl.evalP pool ρ = vbl
  unfold ddAddB ddAdd
  try dsimp only [List.reverseAux]
  simp only [ev_var, get0, getS, ev_f64, ev_word, ev_neg, ev_add, ev_sub, ev_mul, ev_div, ev_bits,
      ev_ofBits, ev_and, ev_iadd, ev_shr, ev_trunc, ev_table, ev_lt, ev_let, ev_note, ev_un2,
          ev_tcons,
      ev_tnil, pr, Prod.mk.eta, t2sIR_eval, f2sIR_eval]

theorem ddAddB_nofail : (ddAddB).hasFail = false := by
  simp [ddAddB, Exp.hasFail, pdMAIR_nofail, pdTPIR_nofail, t2sIR_nofail, f2sIR_nofail]

theorem ddAddIR_nofail {Γ : List Ty} (ah al bh bl : Exp Γ .f64) :
    (ddAddIR ah al bh bl).hasFail = (ah.hasFail || al.hasFail || bh.hasFail || bl.hasFail) := by
  simp [ddAddIR, Exp.hasFail, ddAddB_nofail, Bool.or_assoc]

/-- `ddAddD`. -/
def ddAddDB : Exp [.f64, .f64, .f64] ddT :=
  .note (.rem "Double-double (h, l) plus the double b.") <|
  .unpack (names := ["s", "e"]) (t2sIR (v# 2) (v# 0)) <|
  f2sIR (v# 1) (.add64 (v# 0) (v# 3))

def ddAddDIR {Γ : List Ty} (h l b : Exp Γ .f64) : Exp Γ ddT :=
  .call (ps := [.f64, .f64, .f64]) (params := ["h", "l", "b"]) "gam64_ddaddd" .hot (ddAddDB) (.tcons
      (h) (.tcons (l) (.tcons
      (b) (.tnil))))

theorem ddAddDIR_eval {Γ : List Ty} (h l b : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (ddAddDIR h l b).evalP pool ρ = pr (ddAddD ((h.evalP pool ρ), (l.evalP pool ρ)) (b.evalP pool
        ρ)) := by
  unfold ddAddDIR
  rw [ev_call3]
  generalize h.evalP pool ρ = vh
  generalize l.evalP pool ρ = vl
  generalize b.evalP pool ρ = vb
  unfold ddAddDB ddAddD
  try dsimp only [List.reverseAux]
  simp only [ev_var, get0, getS, ev_f64, ev_word, ev_neg, ev_add, ev_sub, ev_mul, ev_div, ev_bits,
      ev_ofBits, ev_and, ev_iadd, ev_shr, ev_trunc, ev_table, ev_lt, ev_let, ev_note, ev_un2,
          ev_tcons,
      ev_tnil, pr, Prod.mk.eta, t2sIR_eval, f2sIR_eval]

theorem ddAddDB_nofail : (ddAddDB).hasFail = false := by
  simp [ddAddDB, Exp.hasFail, pdMAIR_nofail, pdTPIR_nofail, t2sIR_nofail, f2sIR_nofail]

theorem ddAddDIR_nofail {Γ : List Ty} (h l b : Exp Γ .f64) :
    (ddAddDIR h l b).hasFail = (h.hasFail || l.hasFail || b.hasFail) := by
  simp [ddAddDIR, Exp.hasFail, ddAddDB_nofail, Bool.or_assoc]

/-- `Mathri.Tgamma.ddMD`. -/
def ddMDB (nf : Bool) : Exp [.f64, .f64, .f64] ddT :=
  .note (.rem "Double-double (h, l) times the double f, not renormalised.") <|
  .let_ "p" (.mul64 (v# 2) (v# 0)) <|
  .tcons ((v# 0)) (.tcons (pdMAIR nf (v# 2) (v# 1) (pdTPIR nf (v# 3) (v# 1) (v# 0))) .tnil)

def ddMDIR (nf : Bool) {Γ : List Ty} (h l f : Exp Γ .f64) : Exp Γ ddT :=
  .call (ps := [.f64, .f64, .f64]) (params := ["h", "l", "f"]) (nm nf "gam64_ddmd") .hot (ddMDB nf)
      (.tcons (h) (.tcons (l)
      (.tcons (f) (.tnil))))

theorem ddMDIR_eval (nf : Bool) {Γ : List Ty} (h l f : Exp Γ .f64) (pool : Nat → Binary32) (ρ :
    Env Γ) :
    (ddMDIR nf h l f).evalP pool ρ = pr (Mathri.Tgamma.ddMD nf (h.evalP pool ρ) (l.evalP pool ρ)
        (f.evalP pool ρ)) := by
  unfold ddMDIR
  rw [ev_call3]
  generalize h.evalP pool ρ = vh
  generalize l.evalP pool ρ = vl
  generalize f.evalP pool ρ = vf
  unfold ddMDB Mathri.Tgamma.ddMD
  try dsimp only [List.reverseAux]
  simp only [ev_var, get0, getS, ev_f64, ev_word, ev_neg, ev_add, ev_sub, ev_mul, ev_div, ev_bits,
      ev_ofBits, ev_and, ev_iadd, ev_shr, ev_trunc, ev_table, ev_lt, ev_let, ev_note, ev_un2,
          ev_tcons,
      ev_tnil, pr, Prod.mk.eta, pdMAIR_eval, pdTPIR_eval]

theorem ddMDB_nofail (nf : Bool) : (ddMDB nf).hasFail = false := by
  cases nf <;> simp [ddMDB, Exp.hasFail, pdMAIR_nofail, pdTPIR_nofail]

theorem ddMDIR_nofail (nf : Bool) {Γ : List Ty} (h l f : Exp Γ .f64) :
    (ddMDIR nf h l f).hasFail = (h.hasFail || l.hasFail || f.hasFail) := by
  simp [ddMDIR, Exp.hasFail, ddMDB_nofail, Bool.or_assoc]

/-- Horner's scheme (`hornD`). -/
def hornIR (nf : Bool) {Γ : List Ty} (z : Exp Γ .f64) : List (Exp Γ .f64) → Exp Γ .f64
  | [] => .f64 0
  | [c] => c
  | c :: c' :: cs => pdMAIR nf (hornIR nf z (c' :: cs)) z c

theorem hornIR_eval (nf : Bool) {Γ : List Ty} (z : Exp Γ .f64) (pool : Nat → Binary32)
    (ρ : Env Γ) : ∀ cs : List (Exp Γ .f64),
    (hornIR nf z cs).evalP pool ρ = hornD nf (z.evalP pool ρ) (cs.map fun c => c.evalP pool ρ)
  | [] => rfl
  | [_] => rfl
  | c :: c' :: cs => by
    simp only [hornIR, pdMAIR_eval, hornIR_eval nf z pool ρ (c' :: cs), List.map_cons, hornD]

/-- The chain of products (`ddChain`) over the slots `f k`, in a context `Δ`: the slot reads it
under the pair `[l, h]`. -/
def chainIR (nf : Bool) {Δ : List Ty} (f : ℕ → Exp (.f64 :: .f64 :: Δ) .f64) :
    Exp Δ ddT → List ℕ → Exp Δ ddT
  | p, [] => p
  | p, k :: ks => chainIR nf f (.unpack (names := ["h", "l"]) p (ddMDIR nf (v# 1) (v# 0) (f k))) ks

theorem chainIR_eval (nf : Bool) {Δ : List Ty} (f : ℕ → Exp (.f64 :: .f64 :: Δ) .f64)
    (pool : Nat → Binary32) (ρ : Env Δ) (g : ℕ → Binary64)
    (hg : ∀ k h l, (f k).evalP pool (.cons l (.cons h ρ)) = g k) :
    ∀ (ks : List ℕ) (p : Exp Δ ddT) (v : Binary64 × Binary64), p.evalP pool ρ = pr v →
      (chainIR nf f p ks).evalP pool ρ = pr (Mathri.Tgamma.ddChain nf v (ks.map g))
  | [], _, _, h => h
  | k :: ks, p, v, h => by
    refine chainIR_eval nf f pool ρ g hg ks _ (Mathri.Tgamma.ddMD nf v.1 v.2 (g k)) ?_
    have e : (Exp.unpack (names := ["h", "l"]) p (ddMDIR nf (v# 1) (v# 0) (f k))).evalP pool ρ =
        (ddMDIR nf (v# 1) (v# 0) (f k)).evalP pool (.cons v.2 (.cons v.1 ρ)) := by
      simp only [Exp.evalP, h, pr, Env.pushT, List.reverseAux]
    rw [e, ddMDIR_eval]
    simp only [Exp.evalP, Env.get, hg]

theorem hornIR_nofail (nf : Bool) {Γ : List Ty} (z : Exp Γ .f64) (hz : z.hasFail = false) :
    ∀ cs : List (Exp Γ .f64), (∀ c ∈ cs, c.hasFail = false) → (hornIR nf z cs).hasFail = false
  | [], _ => rfl
  | [c], h => h c List.mem_cons_self
  | c :: c' :: cs, h => by
    have ih := hornIR_nofail nf z hz (c' :: cs) fun d hd => h d (List.mem_cons_of_mem _ hd)
    simp only [hornIR, pdMAIR_nofail, ih, hz, h c List.mem_cons_self, Bool.or_false]

theorem hornM_nofail (nf : Bool) {Γ : List Ty} (z : Exp Γ .f64) (hz : z.hasFail = false)
    (g : ℕ → Exp Γ .f64) (hg : ∀ k, (g k).hasFail = false) (n : ℕ) :
    (hornIR nf z ((List.range n).map g)).hasFail = false := by
  refine hornIR_nofail nf z hz _ fun d hd => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hd
  exact hg j

theorem chainIR_nofail (nf : Bool) {Δ : List Ty} (f : ℕ → Exp (.f64 :: .f64 :: Δ) .f64)
    (hf : ∀ k, (f k).hasFail = false) : ∀ (ks : List ℕ) (p : Exp Δ ddT),
    p.hasFail = false → (chainIR nf f p ks).hasFail = false
  | [], _, h => h
  | k :: ks, p, h => chainIR_nofail nf f hf ks _ (by
      simp [Exp.hasFail, ddMDIR_nofail, h, hf])

/-- The word `j` of the row, the index `v# k`. -/
def tabIR {Γ : List Ty} (t : List (BitVec 64)) (i : Exp Γ .u32) : Exp Γ .f64 :=
  .ofBits64 (.table "" t i)

/-- `tailD` of the columns `8 …`, `z` and the row `v# 0`: Estrin's scheme for nine of them. -/
def tailIR (nf : Bool) (c : ℕ → List (BitVec 64)) : ℕ → Exp [.u32, .f64] .f64
  | 17 =>
    .note (.rem "Coefficients c4..c12 of the cell by Estrin's scheme.") <|
    .let_ "z2" (.mul64 (v# 1) (v# 1)) <|
    .let_ "z4" (.mul64 (v# 0) (v# 0)) <|
    pdMAIR nf
      (pdMAIR nf (tabIR (c 16) (v# 2)) (v# 0) (pdMAIR nf
        (pdMAIR nf (tabIR (c 15) (v# 2)) (v# 3) (tabIR (c 14) (v# 2))) (v# 1)
        (pdMAIR nf (tabIR (c 13) (v# 2)) (v# 3) (tabIR (c 12) (v# 2))))) (v# 0)
      (pdMAIR nf (pdMAIR nf (tabIR (c 11) (v# 2)) (v# 3) (tabIR (c 10) (v# 2))) (v# 1)
        (pdMAIR nf (tabIR (c 9) (v# 2)) (v# 3) (tabIR (c 8) (v# 2))))
  | n => hornIR nf (v# 1) ((List.range (n - 8)).map fun j => tabIR (c (8 + j)) (v# 0))

/-- `cell4` of the row `i` of a table with `n` columns. -/
def cellB (nf : Bool) (c : ℕ → List (BitVec 64)) (n : ℕ) : Exp [.u32, .f64] ddT :=
  .note (.rem "Cell polynomial in z: the upper part p in double,") <|
  .let_ "p" (tailIR nf c n) <|
  .note (.rem
    "then Horner steps in double-double with c3..c0 (words 0..7 of the row),") <|
  .note (.rem
    "not renormalised until the final Fast2Sum.") <|
  .let_ "u3" (.mul64 (v# 0) (v# 2)) <|
  .unpack (names := ["s3", "e3"]) (t2sIR (tabIR (c 6) (v# 2)) (v# 0)) <|
  .let_ "t3" (.add64 (.add64 (v# 0) (pdTPIR nf (v# 3) (v# 5) (v# 2))) (tabIR (c 7) (v# 4))) <|
  .let_ "u2" (.mul64 (v# 2) (v# 6)) <|
  .unpack (names := ["s2", "e2"]) (t2sIR (tabIR (c 4) (v# 6)) (v# 0)) <|
  .let_ "t2" (pdMAIR nf (v# 3) (v# 9)
    (.add64 (.add64 (v# 0) (pdTPIR nf (v# 5) (v# 9) (v# 2))) (tabIR (c 5) (v# 8)))) <|
  .let_ "u1" (.mul64 (v# 2) (v# 10)) <|
  .unpack (names := ["s1", "e1"]) (t2sIR (tabIR (c 2) (v# 10)) (v# 0)) <|
  .let_ "t1" (pdMAIR nf (v# 3) (v# 13)
    (.add64 (.add64 (v# 0) (pdTPIR nf (v# 5) (v# 13) (v# 2))) (tabIR (c 3) (v# 12)))) <|
  .let_ "u0" (.mul64 (v# 2) (v# 14)) <|
  .unpack (names := ["s0", "e0"]) (t2sIR (tabIR (c 0) (v# 14)) (v# 0)) <|
  .let_ "t0" (pdMAIR nf (v# 3) (v# 17)
    (.add64 (.add64 (v# 0) (pdTPIR nf (v# 5) (v# 17) (v# 2))) (tabIR (c 1) (v# 16)))) <|
  f2sIR (v# 2) (v# 0)

/-- `cell4` as the C function `name`. -/
def cellIR (nf : Bool) (name : String) (c : ℕ → List (BitVec 64)) (n : ℕ) {Γ : List Ty}
    (z : Exp Γ .f64) (i : Exp Γ .u32) : Exp Γ ddT :=
  .call (ps := [.f64, .u32]) (params := ["z", "i"]) (nm nf name) .hot (cellB nf c n) (.tcons z
      (.tcons i .tnil))

theorem absD_nofail {Γ : List Ty} (a : Exp Γ .f64) : (absD a).hasFail = a.hasFail := by
  simp [absD, Exp.hasFail]

theorem tabIR_nofail {Γ : List Ty} (t : List (BitVec 64)) (i : Exp Γ .u32) :
    (tabIR t i).hasFail = i.hasFail := by simp [tabIR, Exp.hasFail]

private theorem tailIR_nofail (nf : Bool) (c : ℕ → List (BitVec 64)) (n : ℕ) :
    (tailIR nf c n).hasFail = false := by
  unfold tailIR
  split
  · simp [Exp.hasFail, tabIR_nofail, pdMAIR_nofail]
  · refine hornIR_nofail nf _ (by simp [Exp.hasFail]) _ fun d hd => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hd
    simp [tabIR, Exp.hasFail]

theorem cellIR_nofail (nf : Bool) (name : String) (c : ℕ → List (BitVec 64)) (n : ℕ)
    {Γ : List Ty} (z : Exp Γ .f64) (i : Exp Γ .u32) :
    (cellIR nf name c n z i).hasFail = (z.hasFail || i.hasFail) := by
  have b : (cellB nf c n).hasFail = false := by
    simp [cellB, tailIR_nofail, tabIR_nofail, Exp.hasFail, pdMAIR_nofail, pdTPIR_nofail,
      t2sIR_nofail, f2sIR_nofail]
  simp [cellIR, Exp.hasFail, b, Bool.or_assoc]

/-- The value of `tailIR`: `tailD` of the words of the row. -/
private theorem tailIR_eval (nf : Bool) (c : ℕ → List (BitVec 64)) (n : ℕ) (vz : Binary64)
    (vi : BitVec 32) (pool : Nat → Binary32) (ws : List Nat) (hn : ws.length = n) (h8 : 8 ≤ n)
    (hw : ∀ j < n, ((c j).getD (vi.toNat % (c j).length) 0).toNat = ws.getD j 0) :
    (tailIR nf c n).evalP pool (.cons vi (.cons vz .nil)) = tailD nf vz ((ws.drop 8).map fw) := by
  have hl : ((List.range (n - 8)).map fun j => fw (ws.getD (8 + j) 0)) =
      (ws.drop 8).map fw := by
    refine List.ext_getElem (by simp [hn]) fun k h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_drop]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at h2; omega)]
    rfl
  have horn : ((List.range (n - 8)).map fun j =>
      fw ((c (8 + j)).getD (vi.toNat % (c (8 + j)).length) 0).toNat) = (ws.drop 8).map fw := by
    rw [← hl]
    refine List.map_congr_left fun j hj => ?_
    rw [hw (8 + j) (by have := List.mem_range.1 hj; omega)]
  unfold tailIR
  split
  · rw [← hl]
    have e : (List.range (17 - 8)).map (fun j => fw (ws.getD (8 + j) 0)) =
        [fw (ws.getD 8 0), fw (ws.getD 9 0), fw (ws.getD 10 0), fw (ws.getD 11 0),
          fw (ws.getD 12 0), fw (ws.getD 13 0), fw (ws.getD 14 0), fw (ws.getD 15 0),
          fw (ws.getD 16 0)] := rfl
    rw [e]
    simp only [tailD, tabIR, ev_var, get0, getS, ev_mul, ev_table, ev_let, ev_note, ev_ofBits,
        pdMAIR_eval,
      hw 8 (by omega), hw 9 (by omega), hw 10 (by omega), hw 11 (by omega), hw 12 (by omega),
      hw 13 (by omega), hw 14 (by omega), hw 15 (by omega), hw 16 (by omega)]
  · rename_i h17
    have h17' : n ≠ 17 := by assumption
    have h9 : ((ws.drop 8).map fw).length ≠ 9 := by
      rw [List.length_map, List.length_drop]; omega
    have t : tailD nf vz ((ws.drop 8).map fw) = hornD nf vz ((ws.drop 8).map fw) := by
      unfold tailD
      split
      · rename_i heq; exact absurd (congrArg List.length heq) (by simpa using h9)
      · rfl
    rw [t, hornIR_eval]
    simp only [List.map_map, Function.comp_def, tabIR, ev_var, get0, getS, ev_table, ev_ofBits,
      horn]

/-- The value of `cellIR`: `cell4` of the words of the row. -/
theorem cellIR_eval (nf : Bool) (name : String) (c : ℕ → List (BitVec 64)) (n : ℕ)
    {Γ : List Ty} (z : Exp Γ .f64) (i : Exp Γ .u32) (pool : Nat → Binary32) (ρ : Env Γ)
    (ws : List Nat) (hn : ws.length = n) (h8 : 8 ≤ n)
    (hw : ∀ j < n, ((c j).getD ((i.evalP pool ρ).toNat % (c j).length) 0).toNat = ws.getD j 0) :
    (cellIR nf name c n z i).evalP pool ρ = pr (cell4 nf ws (z.evalP pool ρ)) := by
  unfold cellIR
  rw [ev_callC]
  generalize i.evalP pool ρ = vi at hw ⊢
  generalize z.evalP pool ρ = vz
  unfold cellB cell4 cellS0 cellS cellTp
  try dsimp only [List.reverseAux]
  rw [ev_note, ev_let, ev_note, tailIR_eval nf c n vz vi pool ws hn h8 hw]
  generalize tailD nf vz ((ws.drop 8).map fw) = p
  simp only [tabIR, ev_var, get0, getS, ev_add, ev_mul, ev_table, ev_let, ev_note, ev_un2,
      ev_ofBits,
    t2sIR_eval, f2sIR_eval, pdMAIR_eval, pdTPIR_eval, pr, fw_def, hw 0 (by omega),
    hw 1 (by omega), hw 2 (by omega), hw 3 (by omega), hw 4 (by omega),
    hw 5 (by omega), hw 6 (by omega), hw 7 (by omega)]

/-! ## `log`, `exp`, Stirling -/

private theorem idx_word (w : ℕ) (h : w < 2 ^ 64) :
    ((BitVec.ofNat 64 w >>> 44 &&& 255#64).setWidth 32).toNat = w / 2 ^ 44 % 256 := by
  have e : (255#64).toNat = 2 ^ 8 - 1 := by decide
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h, e, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  omega

private theorem mant_word (w : ℕ) (h : w < 2 ^ 64) :
    ((BitVec.ofNat 64 w &&& 0x000fffffffffffff#64) + 0x3ff0000000000000#64).toNat =
      w % 2 ^ 52 + 0x3ff0000000000000 := by
  have e : (0x000fffffffffffff#64).toNat = 2 ^ 52 - 1 := by decide
  have e2 : (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, e, e2,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem expo_word (w : ℕ) (h : w < 2 ^ 64) :
    (0x4330000000000000#64 + (BitVec.ofNat 64 w >>> 52 &&& 2047#64)).toNat =
      0x4330000000000000 + w / 2 ^ 52 % 2048 := by
  have e : (2047#64).toNat = 2 ^ 11 - 1 := by decide
  have e2 : (0x4330000000000000#64).toNat = 0x4330000000000000 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat w,
    Nat.mod_eq_of_lt h, e, e2, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  omega

private theorem scale_word (w : ℕ) (h : w < 2 ^ 64) :
    (0x7ff0000000000000#64 - (BitVec.ofNat 64 w &&& 0x7ff0000000000000#64)).toNat =
      0x7ff0000000000000 - w / 2 ^ 52 % 2048 * 2 ^ 52 := by
  have e : (BitVec.ofNat 64 w &&& 0x7ff0000000000000#64).toNat =
      w / 2 ^ 52 % 2048 * 2 ^ 52 := by
    have m : (0x7ff0000000000000#64).toNat = (2 ^ 11 - 1) <<< 52 := by decide
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, m, ← Nat.shiftLeft_eq,
      ← Nat.shiftRight_eq_div_pow, show (2048 : ℕ) = 2 ^ 11 by norm_num]
    refine Nat.eq_of_testBit_eq fun j => ?_
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
    by_cases hj : 52 ≤ j
    · simp only [hj, ge_iff_le, decide_true, Bool.true_and, Nat.add_sub_cancel' hj]
      rw [Bool.and_comm]
    · simp [hj]
  have m : (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 := by decide
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e, m]; omega), e, m]

private theorem ln_small : small64 lnR = true ∧ small64 lnTh = true ∧ small64 lnTl = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

private theorem ln_len : lnR.length = 256 ∧ lnTh.length = 256 ∧ lnTl.length = 256 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

private theorem ln_get (t : List Nat) (s : small64 t = true) (l : t.length = 256) (i : ℕ) :
    ((words t).getD (i % 256 % (words t).length) 0).toNat = t.getD (i % 256) 0 := by
  rw [words_length, l, Nat.mod_mod, words_get s (by rw [l]; exact Nat.mod_lt _ (by norm_num))]

/-- `lnDD`: `v# 0` is `a.2`, `v# 1` is `a.1`. -/
def lnDDB (nf : Bool) : Exp [.f64, .f64] ddT :=
  .note (.rem
    "Natural log of ah + al: ah = 2^e * m with 1 <= m < 2, R ~ 1/m from a table indexed") <|
  .note (.rem
    "by the top 8 bits, and m * R = 1 + w with |w| < 2^-9, (W, wl) exactly.") <|
  .let_ "w" (.bits64 (v# 1)) <|
  .let_ "i" (.trunc (.and (.shr (v# 0) 44) (.word 255#64))) <|
  .let_ "m" (.ofBits64 (.iadd (.and (v# 1) (.word 0x000fffffffffffff#64)) (.word
      0x3ff0000000000000#64))) <|
  .let_ "ml" (.mul64 (.mul64 (v# 3) (.ofBits64 (.isub (.word 0x7ff0000000000000#64)
    (.and (v# 2) (.word 0x7ff0000000000000#64))))) (.f64 0x3fe0000000000000)) <|
  .let_ "R" (tabIR (words lnR) (v# 2)) <|
  .let_ "p" (.mul64 (v# 2) (v# 0)) <|
  .unpack (names := ["W", "wl"]) (f2sIR (.sub64 (v# 0) (.f64 0x3ff0000000000000)) (pdMAIR nf (v# 2)
      (v# 1) (pdTPIR nf (v#
      3) (v# 1) (v# 0)))) <|
  .note (.rem "\nlog(1 + w) = w - w^2/2 + w^3 * q(w).") <|
  .let_ "u2" (.mul64 (v# 1) (v# 1)) <|
  .let_ "u4" (.mul64 (v# 0) (v# 0)) <|
  .let_ "q" (pdMAIR nf (pdMAIR nf
      (pdMAIR nf (pdMAIR nf (.f64 (fc.getD 34 0)) (v# 3) (.f64 (fc.getD 33 0))) (v# 1)
        (pdMAIR nf (.f64 (fc.getD 32 0)) (v# 3) (.f64 (fc.getD 31 0)))) (v# 0)
      (pdMAIR nf (pdMAIR nf (.f64 (fc.getD 30 0)) (v# 3) (.f64 (fc.getD 29 0))) (v# 1)
        (pdMAIR nf (.f64 (fc.getD 28 0)) (v# 3) (.f64 (fc.getD 27 0))))) (v# 3)
    (.f64 (fc.getD 26 0))) <|
  .note (.rem "\nAdd -log R (table, two parts) and e * log 2 (split), by 2Sums.") <|
  .let_ "ef" (.sub64 (.sub64 (.ofBits64 (.iadd (.word 0x4330000000000000#64) (.and (.shr (v# 10) 52)
      (.word 2047#64)))) (.f64 0x4330000000000000)) (.f64 0x408ff80000000000)) <|
  .unpack (names := ["s1", "e1"]) (t2sIR (.mul64 (v# 0) (.f64 (fc.getD 0 0))) (tabIR (words lnTh)
      (v# 10))) <|
  .unpack (names := ["s2", "e2"]) (t2sIR (v# 1) (v# 7)) <|
  .let_ "h" (.neg64 (.mul64 (.f64 0x3fe0000000000000) (v# 7))) <|
  .let_ "he" (.neg64 (.mul64 (.f64 0x3fe0000000000000) (pdTPIR nf (v# 10) (v# 10) (v# 8)))) <|
  .unpack (names := ["s3", "e3"]) (t2sIR (v# 3) (v# 1)) <|
  f2sIR (v# 1) (.add64 (.add64 (.add64 (.add64 (v# 6) (v# 4)) (.add64 (v# 0) (v# 2)))
    (.add64 (.add64 (.mul64 (v# 8) (.f64 (fc.getD 1 0))) (tabIR (words lnTl) (v# 18)))
      (.sub64 (v# 12) (.mul64 (v# 13) (v# 12))))) (.mul64 (.mul64 (v# 11) (v# 13)) (v# 9)))

def lnDDIR (nf : Bool) {Γ : List Ty} (a b : Exp Γ .f64) : Exp Γ ddT :=
  .call (ps := [.f64, .f64]) (params := ["ah", "al"]) (nm nf "gam64_lndd") .hot (lnDDB nf) (.tcons a
      (.tcons b .tnil))

theorem lnDDIR_nofail (nf : Bool) {Γ : List Ty} (a b : Exp Γ .f64) :
    (lnDDIR nf a b).hasFail = (a.hasFail || b.hasFail) := by
  have b' : (lnDDB nf).hasFail = false := by
    unfold lnDDB
    simp only [Exp.hasFail, tabIR_nofail, pdMAIR_nofail, pdTPIR_nofail, f2sIR_nofail,
      t2sIR_nofail, Bool.or_false]
  simp [lnDDIR, Exp.hasFail, b', Bool.or_assoc]

theorem lnDDIR_eval (nf : Bool) {Γ : List Ty} (a b : Exp Γ .f64) (pool : Nat → Binary32)
    (ρ : Env Γ) :
    (lnDDIR nf a b).evalP pool ρ = pr (lnDD nf (a.evalP pool ρ, b.evalP pool ρ)) := by
  unfold lnDDIR
  rw [ev_call2]
  generalize a.evalP pool ρ = va
  generalize b.evalP pool ρ = vb
  have hw := toNatBits_lt64 va
  unfold lnDDB lnDD tabIR fcw
  try dsimp only [List.reverseAux]
  simp only [ev_var, get0, getS, ev_f64, ev_word, ev_neg, ev_add, ev_sub, ev_mul, ev_div, ev_bits,
    ev_ofBits, ev_and, ev_iadd, ev_shr, ev_trunc, ev_table, ev_lt, ev_let, ev_note, ev_un2,
        ev_tcons,
    ev_tnil, f2sIR_eval, t2sIR_eval, ev_isub, pdMAIR_eval,
    pdTPIR_eval, pr, Prod.mk.eta, List.map_map, List.map_cons, List.map_nil,
    Function.comp_def, idx_word _ hw, mant_word _ hw, expo_word _ hw, scale_word _ hw,
    ln_get _ ln_small.1 ln_len.1, ln_get _ ln_small.2.1 ln_len.2.1,
    ln_get _ ln_small.2.2 ln_len.2.2]

/-- `stirDD`. -/
def stirB (nf : Bool) : Exp [.f64, .f64, .f64] ddT :=
  .note (.rem
    "Stirling for 8.5 <= y < 2^52, with (lh, ll) ~ log y:") <|
  .note (.rem
    "(y - 1/2) log y - y + log(2 pi)/2 + series in 1/y. (r, rl) ~ 1/y.") <|
  .let_ "r" (.div64 (.f64 0x3ff0000000000000) (v# 2)) <|
  .let_ "rr" (match nf with
    | true => .sub64 (.sub64 (.f64 0x3ff0000000000000) (.mul64 (v# 0) (v#
      3))) (pdTPIR nf (v# 0) (v# 3) (.mul64 (v# 0) (v# 3)))
    | false => pdMAIR nf (.neg64 (v#
      0)) (v# 3) (.f64 0x3ff0000000000000)) <|
  .let_ "rl" (.mul64 (v# 0) (v# 1)) <|
  .note (.rem "\nSeries: r * (s1 + q * S(q)), q = r^2.") <|
  .let_ "q" (.mul64 (v# 2) (v# 2)) <|
  .let_ "T" (.mul64 (v# 0) (hornIR nf (v# 0) ((List.range 15).map fun k => .f64 (fc.getD (11 + k)
      0)))) <|
  .unpack (names := ["ch", "cl"]) (ddAddDIR (.f64 (fc.getD 10 0)) (.f64 (fc.getD 6 0)) (v# 0)) <|
  .unpack (names := ["sh", "sl"]) (ddMulIR nf (v# 1) (v# 0) (v# 6) (v# 4)) <|
  .note (.rem "\nAdd (y - 1/2) log y, -y and the constant.") <|
  .unpack (names := ["ah", "al"]) (ddMulDIR nf (v# 10) (v# 9) (.sub64 (v# 11) (.f64
      0x3fe0000000000000))) <|
  .unpack (names := ["bh", "bl"]) (ddAddDIR (v# 1) (v# 0) (.neg64 (v# 13))) <|
  .unpack (names := ["dh", "dl"]) (ddAddIR (v# 1) (v# 0) (.f64 (fc.getD 7 0)) (.f64 (fc.getD 8 0)))
      <|
  ddAddIR (v# 1) (v# 0) (v# 7) (v# 6)

def lgfStirIR (nf : Bool) {Γ : List Ty} (y lh ll : Exp Γ .f64) : Exp Γ ddT :=
  .call (ps := [.f64, .f64, .f64]) (params := ["y", "lh", "ll"]) (nm nf "gam64_stir") .hot (stirB
      nf) (.tcons y (.tcons lh
    (.tcons ll .tnil)))

theorem lgfStirIR_nofail (nf : Bool) {Γ : List Ty} (y lh ll : Exp Γ .f64) :
    (lgfStirIR nf y lh ll).hasFail = (y.hasFail || lh.hasFail || ll.hasFail) := by
  have b : (stirB nf).hasFail = false := by
    unfold stirB
    cases nf <;> simp only [Exp.hasFail, pdMAIR_nofail, pdTPIR_nofail, ddAddDIR_nofail,
      ddMulIR_nofail, ddMulDIR_nofail, ddAddIR_nofail, Bool.or_false]
    all_goals exact hornM_nofail _ _ rfl _ (fun _ => rfl) _
  simp [lgfStirIR, Exp.hasFail, b, Bool.or_assoc]

theorem lgfStirIR_eval (nf : Bool) {Γ : List Ty} (y lh ll : Exp Γ .f64) (pool : Nat → Binary32)
    (ρ : Env Γ) :
    (lgfStirIR nf y lh ll).evalP pool ρ =
      pr (stirDD nf (y.evalP pool ρ) (lh.evalP pool ρ, ll.evalP pool ρ)) := by
  unfold lgfStirIR
  rw [ev_call3]
  generalize y.evalP pool ρ = vy
  generalize lh.evalP pool ρ = vh
  generalize ll.evalP pool ρ = vl
  cases nf <;>
    (unfold stirB stirDD fcw
     try dsimp only [List.reverseAux]
     simp only [ev_var, get0, getS, ev_f64, ev_word, ev_neg, ev_add, ev_sub, ev_mul, ev_div,
       ev_bits, ev_ofBits, ev_and, ev_iadd, ev_shr, ev_trunc, ev_table, ev_lt, ev_let, ev_note,
           ev_un2,
       ev_tcons, ev_tnil, hornIR_eval, ddAddDIR_eval, ddMulIR_eval, ddMulDIR_eval, ddAddIR_eval,
       pdMAIR_eval, pdTPIR_eval, pr, Prod.mk.eta, List.map_map, Function.comp_def,
       Bool.false_eq_true, ↓reduceIte])

end Mathri.Lgamma
