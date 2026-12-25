/-
The quick kernel of the binary64 `tgamma` (`Mathri.Tgamma.F64.Quick`) in MathriIR: `tgQShellIR`, its value
(`tgQShellIR_eval`), and that it has no `fail` node of its own.
-/
module

public import Mathri.Tgamma.F64.Quick
public import Mathri.IR.Cold
public import Mathri.Tgamma.Spec
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.Pow FloatLib.Floats
open Mathri.Tgamma (row16 row16_getD)

/-- The word `k` of the row that starts at `r`, as a binary64. -/
def rowIR {Γ : List Ty} (T : List (BitVec 64)) (r : Exp Γ .u32) (k : ℕ) : Exp Γ .f64 :=
  .ofBits64 (.table "" T (.iadd r (.word (BitVec.ofNat 32 k))))

/-- A cell, on `[r, z]`, `r` the start of its row (`Mathri.Lgamma.qCell`). -/
def qCellB (nf : Bool) (T : List (BitVec 64)) : Exp [.u32, .f64] ddT :=
  .note (.rem "A cell at z, its row of coefficients at r: q is the part of degree 2 and up,") <|
  .note (.rem "a = c1l + z*q; c0 and c1 are double-doubles, and z*c1h is added to c0h exactly.") <|
  .let_ "z2" (.mul64 (v# 1) (v# 1)) <|
  .let_ "z4" (.mul64 (v# 0) (v# 0)) <|
  -- [z4, z2, r, z]
  .let_ "q" (pdMAIR nf
      (pdMAIR nf (rowIR T (v# 2) 12) (v# 0) (pdMAIR nf
        (pdMAIR nf (rowIR T (v# 2) 11) (v# 3) (rowIR T (v# 2) 10)) (v# 1)
        (pdMAIR nf (rowIR T (v# 2) 9) (v# 3) (rowIR T (v# 2) 8)))) (v# 0)
      (pdMAIR nf (pdMAIR nf (rowIR T (v# 2) 7) (v# 3) (rowIR T (v# 2) 6)) (v# 1)
        (pdMAIR nf (rowIR T (v# 2) 5) (v# 3) (rowIR T (v# 2) 4)))) <|
  -- [a, q, z4, z2, r, z]; [c1, a, …]; [p, c1, a, …]
  .let_ "a" (pdMAIR nf (v# 4) (v# 0) (rowIR T (v# 3) 3)) <|
  .let_ "c1h" (rowIR T (v# 4) 2) <|
  .let_ "p" (.mul64 (v# 6) (v# 0)) <|
  -- [e, h, p, c1, a, q, z4, z2, r, z]
  .unpack (names := ["h", "e"]) (f2sIR (rowIR T (v# 6) 0) (v# 0)) <|
  .tcons (v# 1) (.tcons (pdMAIR nf (v# 9) (v# 4)
    (.add64 (.add64 (v# 0) (pdTPIR nf (v# 9) (v# 3) (v# 2))) (rowIR T (v# 8) 1))) .tnil)

/-- The cell as the C function `name`. -/
def qCellIR (nf : Bool) (name : String) (T : List (BitVec 64)) {Γ : List Ty} (z : Exp Γ .f64)
    (r : Exp Γ .u32) : Exp Γ ddT :=
  .call (ps := [.f64, .u32]) (params := ["z", "r"]) (nm nf name) .hot (qCellB nf T) (.tcons z (.tcons r .tnil))

theorem rowIR_eval {Γ : List Ty} (T : List (BitVec 64)) (r : Exp Γ .u32) (i : BitVec 32) (k : ℕ)
    {L : ℕ} (hk : k < L) (pool : Nat → Binary32) (ρ : Env Γ) (hr : r.evalP pool ρ = i <<< 4) :
    (rowIR T r k).evalP pool ρ = fw ((row16 T L i).getD k 0) := by
  rw [row16_getD T i hk]
  simp only [rowIR, ev_ofBits, ev_table, ev_iadd, ev_word, hr]

theorem qCellIR_eval (nf : Bool) (name : String) (T : List (BitVec 64)) {Γ : List Ty}
    (z : Exp Γ .f64) (r : Exp Γ .u32) (i : BitVec 32) (pool : Nat → Binary32) (ρ : Env Γ)
    (hr : r.evalP pool ρ = i <<< 4) :
    (qCellIR nf name T z r).evalP pool ρ = pr (qCell nf (row16 T 13 i) (z.evalP pool ρ)) := by
  unfold qCellIR
  rw [ev_callC, hr]
  generalize z.evalP pool ρ = vz
  have r := fun (k : ℕ) (hk : k < 13) => row16_getD (L := 13) T i hk
  have hd : ((row16 T 13 i).drop 4).map fw = [fw ((row16 T 13 i).getD 4 0),
      fw ((row16 T 13 i).getD 5 0), fw ((row16 T 13 i).getD 6 0), fw ((row16 T 13 i).getD 7 0),
      fw ((row16 T 13 i).getD 8 0), fw ((row16 T 13 i).getD 9 0), fw ((row16 T 13 i).getD 10 0),
      fw ((row16 T 13 i).getD 11 0), fw ((row16 T 13 i).getD 12 0)] := rfl
  unfold qCellB qCell
  rw [hd]
  dsimp only [List.reverseAux]
  simp only [rowIR, ev_note, ev_let, ev_un2, ev_tcons, ev_tnil, ev_mul, ev_add, ev_var, get0, getS, ev_ofBits,
    ev_table, ev_iadd, ev_word, pdMAIR_eval, pdTPIR_eval, f2sIR_eval, pr, tailD, r 0 (by norm_num), r 1 (by norm_num), r 2 (by norm_num), r 3 (by norm_num), r 4 (by norm_num), r 5 (by norm_num), r 6 (by norm_num), r 7 (by norm_num), r 8 (by norm_num), r 9 (by norm_num), r 10 (by norm_num), r 11 (by norm_num), r 12 (by norm_num)]

theorem rowIR_nofail {Γ : List Ty} (T : List (BitVec 64)) (r : Exp Γ .u32) (k : ℕ) :
    (rowIR T r k).hasFail = r.hasFail := by simp [rowIR, Exp.hasFail]

theorem qCellIR_nofail (nf : Bool) (name : String) (T : List (BitVec 64)) {Γ : List Ty}
    (z : Exp Γ .f64) (r : Exp Γ .u32) :
    (qCellIR nf name T z r).hasFail = (z.hasFail || r.hasFail) := by
  simp [qCellIR, qCellB, Exp.hasFail, rowIR_nofail, pdMAIR_nofail, pdTPIR_nofail, f2sIR_nofail]

end Mathri.Lgamma

namespace Mathri.Tgamma

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Lgamma FloatLib.Floats

/-! ## The quotient -/

/-- `qDiv`, on `[Dl, D, l, h]`. -/
def qDivB (nf : Bool) : Exp [.f64, .f64, .f64, .f64] ddT :=
  .note (.rem "(h + l)/(D + Dl) as q and its correction, from the residual h - q*D.") <|
  .let_ "r" (.div64 (.f64 0x3ff0000000000000) (v# 1)) <|
  .let_ "q" (.mul64 (v# 4) (v# 0)) <|
  -- [q, r, Dl, D, l, h]
  .tcons (v# 0) (.tcons (.mul64 (.add64
    (match nf with
      | true => .sub64 (.sub64 (v# 5) (.mul64 (v# 0) (v# 3))) (pdTPIR true (v# 0) (v# 3)
          (.mul64 (v# 0) (v# 3)))
      | false => .fma64 (.neg64 (v# 0)) (v# 3) (v# 5))
    (pdMAIR nf (.neg64 (v# 0)) (v# 2) (v# 4))) (v# 1)) .tnil)

def qDivIR (nf : Bool) {Γ : List Ty} (h l D Dl : Exp Γ .f64) : Exp Γ ddT :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["h", "l", "D", "Dl"]) (nm nf "gam64_qdiv") .hot (qDivB nf)
    (.tcons h (.tcons l (.tcons D (.tcons Dl .tnil))))

theorem qDivIR_eval (nf : Bool) {Γ : List Ty} (h l D Dl : Exp Γ .f64) (pool : Nat → Binary32)
    (ρ : Env Γ) : (qDivIR nf h l D Dl).evalP pool ρ = pr (qDiv nf (h.evalP pool ρ)
      (l.evalP pool ρ) (D.evalP pool ρ) (Dl.evalP pool ρ)) := by
  unfold qDivIR
  rw [ev_call4]
  generalize h.evalP pool ρ = vh
  generalize l.evalP pool ρ = vl
  generalize D.evalP pool ρ = vD
  generalize Dl.evalP pool ρ = vDl
  unfold qDivB qDiv qRes
  cases nf
  · simp only [pdMAIR_eval, pr, Bool.false_eq_true, ite_false, Exp.evalP, Env.get]
    rfl
  · simp only [ev_note, ev_let, ev_tcons, ev_tnil, ev_mul, ev_add, ev_sub, ev_div, ev_neg, ev_var, get0,
      getS, ev_f64, pdMAIR_eval, pdTPIR_eval, pr, ite_true]

theorem qDivIR_nofail (nf : Bool) {Γ : List Ty} (h l D Dl : Exp Γ .f64) :
    (qDivIR nf h l D Dl).hasFail = (h.hasFail || l.hasFail || D.hasFail || Dl.hasFail) := by
  cases nf <;> simp [qDivIR, qDivB, Exp.hasFail, pdMAIR_nofail, pdTPIR_nofail, Bool.or_assoc]

/-! ## The kernel -/

/-- What follows the reduction sees: `[r, z, D, d₂, x₁, d₁, j, s, x]`, `r` the start of the row. -/
abbrev TgDCtx : List Ty := [.u32, .f64, .f64, .f64, .f64, .f64, .u64, .f64, .f64]

/-- The reduction (`Mathri.Lgamma.F64.QuickRed`): `e` in the domain `tgQDom`, `slow` on `x` out of
it. One test and one call of `slow`: SPMD code would run two calls one after the other on a vector
with lanes in both. `z`, which is invalid at `±∞`, waits for the test. -/
def qDomIR {τ : Ty} (e : Exp TgDCtx τ) (slow : (Γ : List Ty) → Exp Γ .f64 → Exp Γ τ) :
    Exp [.f64] τ :=
  -- [s, x]; [j, s, x]; [d1, j, s, x]; [x1, d1, …]; [d2, x1, d1, …]; [D, d2, x1, d1, j, s, x]
  .note (.rem "-1.59 < x < 2.4: s holds x rounded to 1/32, j numbers the cell from -51/32 on.") <|
  .note (.rem "D = d1*d2 with d1 = x below 13/32 and d2 = x + 1 below -19/32, else 1.") <|
  .let_ "s" (.add64 (v# 0) (.f64 wQ47)) <|
  .let_ "j" (.isub (.bits64 (v# 0)) (.word (BitVec.ofNat 64 (wQ47 - 51)))) <|
  .let_ "d1" (.ite (.ult (v# 0) (.word 64#64)) (v# 2) (.f64 0x3ff0000000000000)) <|
  .let_ "x1" (.add64 (v# 3) (.f64 0x3ff0000000000000)) <|
  .let_ "d2" (.ite (.ult (v# 2) (.word 32#64)) (v# 0) (.f64 0x3ff0000000000000)) <|
  .let_ "D" (.mul64 (v# 2) (v# 0)) <|
  .ite (.expect (.ite (.ult (v# 4) (.word 128#64))
      (.lt64 (.f64 0x3c30000000000000) (absD (v# 0))) (.bconst false)) true)
    -- [z, D, d2, x1, d1, j, s, x]
    (.note (.rem "z = x less the center of its cell, r = the start of the cell's row") <|
      .let_ "z" (.sub64 (v# 6) (.sub64 (v# 5) (.f64 wQ47))) <|
      .let_ "r" (.shl (.trunc (.iadd (v# 5) (.iadd
          (.ite (.ult (v# 5) (.word 64#64)) (.word 32#64) (.word 0#64))
          (.ite (.ult (v# 5) (.word 32#64)) (.word 32#64) (.word 0#64))))) 4) e)
    (slow _ (v# 6))

theorem qDomIR_eval {τ : Ty} (e : Exp TgDCtx τ) (slow : (Γ : List Ty) → Exp Γ .f64 → Exp Γ τ)
    (pool : Nat → Binary32) (x : Binary64) (ve vs : τ.denote)
    (hs : ∀ (Γ : List Ty) (y : Exp Γ .f64) (ρ : Env Γ), y.evalP pool ρ = x →
      (slow Γ y).evalP pool ρ = vs)
    (he : ∀ ρ : Env TgDCtx, ρ.get .zero = tgQR x <<< 4 → ρ.get (.succ .zero) = qZ x →
      ρ.get (.succ (.succ .zero)) = tgQD x →
      ρ.get (.succ (.succ (.succ .zero))) = qD2 (qJ x) x →
      ρ.get (.succ (.succ (.succ (.succ (.succ .zero))))) = qD1 (qJ x) x →
      ρ.get (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) = x →
      e.evalP pool ρ = ve) :
    (qDomIR e slow).evalP pool (.cons x .nil) = if tgQDom x then ve else vs := by
  unfold qDomIR
  rw [ev_note, ev_note, ev_let, ev_let, ev_let, ev_let, ev_let, ev_let, ev_ite]
  have hS : (Exp.add64 (v# 0) (.f64 wQ47)).evalP pool (.cons x .nil) = qSh x := by
    rw [ev_add, ev_var, get0, ev_f64]; rfl
  have hJ : (Exp.isub (.bits64 (v# 0)) (.word (BitVec.ofNat 64 (wQ47 - 51)))).evalP pool
      (.cons (t := .f64) (qSh x) (.cons (t := .f64) x .nil)) = qJ x := by
    rw [ev_isub, ev_bits, ev_word, ev_var, get0]; rfl
  rw [hS, hJ]
  have ite1 : ∀ (c : Prop) [Decidable c] (a b : Binary64),
      (if decide c = true then a else b) = if c then a else b := fun c _ a b => by simp
  simp only [ev_expect, ev_lt, ev_ite, ev_ult, ev_add, ev_mul, ev_f64, ev_word, ev_var, ev_bconst,
    get0, getS, absD_eval, ite1]
  have eD : ((if (qJ x).toNat < (64#64).toNat then x else fw 0x3ff0000000000000) *
      (if (qJ x).toNat < (32#64).toNat then x + fw 0x3ff0000000000000
        else fw 0x3ff0000000000000) : Binary64) = tgQD x := rfl
  rw [eD]
  have hc : ((if decide ((qJ x).toNat < (128#64).toNat) = true then
      decide (fw 0x3c30000000000000 < ExecFloat.Binary.abs (tgQD x)) else false) = true) =
      tgQDom x := by
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · split_ifs at h with h1
      exact ⟨by simpa using h1, by simpa using h⟩
    · rw [ite_eq_left (by simpa using h.1)]; simpa using h.2
  by_cases h2 : tgQDom x
  swap
  · rw [ite_eq_right (by rw [hc]; exact h2), ite_eq_right h2]
    exact hs _ _ _ (by simp only [ev_var, getS, get0])
  rw [ite_eq_left (by rw [hc]; exact h2), ite_eq_left h2, ev_note, ev_let, ev_let]
  refine he _ ?_ ?_ (by simp only [getS, get0]) (by simp only [getS, get0]; rfl)
    (by simp only [getS, get0]; rfl) (by simp only [getS, get0])
  · simp only [getS, get0, ev_shl, ev_trunc, ev_iadd, ev_ite, ev_ult, ev_var, ev_word]
    unfold tgQR qI
    simp only [decide_eq_true_eq]
    rfl
  · simp only [getS, get0, ev_sub, ev_var, ev_f64]
    rfl

theorem qDomIR_nofail {τ : Ty} (e : Exp TgDCtx τ) (slow : (Γ : List Ty) → Exp Γ .f64 → Exp Γ τ)
    (he : e.hasFail = false)
    (hs : ∀ (Γ : List Ty) (y : Exp Γ .f64), y.hasFail = false → (slow Γ y).hasFail = false) :
    (qDomIR e slow).hasFail = false := by
  have hv : ∀ (Γ : List Ty) (v : Var Γ .f64), (slow Γ (.var v)).hasFail = false :=
    fun Γ v => hs Γ _ (by simp only [Exp.hasFail])
  simp only [qDomIR, Exp.hasFail, absD_nofail, he, hv, Bool.or_self]

/-- What the kernel sees after the cell: `[l, h, Dl, r, z, D, d₂, x₁, d₁, j, s, x]`. -/
abbrev TgKCtx : List Ty := .f64 :: .f64 :: .f64 :: TgDCtx

/-- What the end of the program sees: `o` and `q`, then `TgKCtx`. -/
abbrev TgQCtx : List Ty := .f64 :: .f64 :: TgKCtx

/-- The program: `e` on the value of `ker`, of the cell, `slow` on `x` where the kernel does not
apply. `name`: the C function of the cell. -/
def qShellIR (nf : Bool) (name : String) (T : List (BitVec 64)) (ker : Exp TgKCtx ddT) {τ : Ty}
    (e : Exp TgQCtx τ) (slow : (Γ : List Ty) → Exp Γ .f64 → Exp Γ τ) : Exp [.f64] τ :=
  qDomIR
    -- [Dl, r, z, D, d2, x1, d1, …]
    (.note (.rem "\nD + Dl = d1*d2 exactly, h + l the cell, q + o the function") <|
      .let_ "Dl" (pdTPIR nf (v# 5) (v# 3) (v# 2)) <|
      .unpack (names := ["h", "l"]) (qCellIR nf name T (v# 2) (v# 1)) <|
      .unpack (names := ["q", "o"]) ker e) slow

/-- **The program**, from the value `ve` of its end and `vs` of `slow`. -/
theorem qShellIR_eval (nf : Bool) (name : String) (T : List (BitVec 64)) (ker : Exp TgKCtx ddT)
    {τ : Ty} (e : Exp TgQCtx τ) (slow : (Γ : List Ty) → Exp Γ .f64 → Exp Γ τ)
    (pool : Nat → Binary32) (x : Binary64) (K : Binary64 × Binary64) (ve vs : τ.denote)
    (hk : ∀ ρ : Env TgKCtx, ρ.get .zero = (qCell nf (row16 T 13 (tgQR x)) (qZ x)).2 →
      ρ.get (.succ .zero) = (qCell nf (row16 T 13 (tgQR x)) (qZ x)).1 →
      ρ.get (.succ (.succ .zero)) = pdTP nf (qD1 (qJ x) x) (qD2 (qJ x) x) (tgQD x) →
      ρ.get (.succ (.succ (.succ (.succ (.succ .zero))))) = tgQD x → ker.evalP pool ρ = pr K)
    (hs : ∀ (Γ : List Ty) (y : Exp Γ .f64) (ρ : Env Γ), y.evalP pool ρ = x →
      (slow Γ y).evalP pool ρ = vs)
    (he : ∀ ρ : Env TgQCtx, ρ.get .zero = K.2 → ρ.get (.succ .zero) = K.1 →
      ρ.get (.succ (.succ (.succ (.succ (.succ .zero))))) = tgQR x <<< 4 →
      ρ.get (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        (.succ .zero))))))))))))) = x → e.evalP pool ρ = ve) :
    (qShellIR nf name T ker e slow).evalP pool (.cons x .nil) = if tgQDom x then ve else vs := by
  unfold qShellIR
  refine qDomIR_eval _ slow pool x ve vs hs fun ρ h0 h5 h1 h2 h4 h8 => ?_
  have hT : (pdTPIR nf (v# 5) (v# 3) (v# 2)).evalP pool ρ =
      pdTP nf (qD1 (qJ x) x) (qD2 (qJ x) x) (tgQD x) := by
    rw [pdTPIR_eval, ev_var, ev_var, ev_var, h1, h2, h4]
  rw [ev_note, ev_let, hT]
  refine (ev_un2 (Γ := .f64 :: TgDCtx) pool (qCellIR nf name T (v# 2) (v# 1))
    (Exp.unpack (Γ := TgKCtx) (names := ["q", "o"]) ker e) _).trans ?_
  rw [qCellIR_eval nf _ T _ _ (tgQR x) _ _ (by rw [ev_var, getS]; exact h0), ev_var]
  simp only [getS]
  rw [h5]
  refine (ev_un2 (Γ := TgKCtx) pool ker e _).trans ?_
  rw [hk _ (by simp only [get0]; rfl) (by simp only [getS, get0]; rfl) (by simp only [getS, get0])
    (by simp only [getS]; exact h1)]
  exact he _ (by simp only [get0]; rfl) (by simp only [getS, get0]; rfl)
    (by simp only [getS]; exact h0) (by simp only [getS]; exact h8)

theorem qShellIR_nofail (nf : Bool) (name : String) (T : List (BitVec 64)) (ker : Exp TgKCtx ddT)
    {τ : Ty} (e : Exp TgQCtx τ) (slow : (Γ : List Ty) → Exp Γ .f64 → Exp Γ τ)
    (hk : ker.hasFail = false) (he : e.hasFail = false)
    (hs : ∀ (Γ : List Ty) (y : Exp Γ .f64), y.hasFail = false → (slow Γ y).hasFail = false) :
    (qShellIR nf name T ker e slow).hasFail = false := by
  refine qDomIR_nofail _ slow ?_ hs
  simp only [Exp.hasFail, pdTPIR_nofail, qCellIR_nofail, Bool.or_self]
  change (false || (false || (ker.hasFail || e.hasFail))) = false
  rw [hk, he]; rfl

/-- The program of `tgamma`: the cells of `Γ` and the quotient. -/
def tgQShellIR (nf : Bool) (T : List (BitVec 64)) {τ : Ty} (e : Exp TgQCtx τ)
    (slow : (Γ : List Ty) → Exp Γ .f64 → Exp Γ τ) : Exp [.f64] τ :=
  qShellIR nf "gam64_tg_qcell" T (qDivIR nf (v# 1) (v# 0) (v# 5) (v# 2)) e slow

theorem tgQShellIR_eval (nf : Bool) (T : List (BitVec 64)) {τ : Ty} (e : Exp TgQCtx τ)
    (slow : (Γ : List Ty) → Exp Γ .f64 → Exp Γ τ) (pool : Nat → Binary32) (x : Binary64)
    (ve vs : τ.denote)
    (hs : ∀ (Γ : List Ty) (y : Exp Γ .f64) (ρ : Env Γ), y.evalP pool ρ = x →
      (slow Γ y).evalP pool ρ = vs)
    (he : ∀ ρ : Env TgQCtx, ρ.get .zero = (tgQK nf T x).2 →
      ρ.get (.succ .zero) = (tgQK nf T x).1 →
      ρ.get (.succ (.succ (.succ (.succ (.succ .zero))))) = tgQR x <<< 4 →
      ρ.get (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        (.succ .zero))))))))))))) = x → e.evalP pool ρ = ve) :
    (tgQShellIR nf T e slow).evalP pool (.cons x .nil) = if tgQDom x then ve else vs :=
  qShellIR_eval nf _ T _ e slow pool x (tgQK nf T x) ve vs
    (fun ρ h0 h1 h3 h4 => by
      rw [qDivIR_eval]
      simp only [ev_var, h0, h1, h3, h4]
      rfl) hs he

theorem tgQShellIR_nofail (nf : Bool) (T : List (BitVec 64)) {τ : Ty} (e : Exp TgQCtx τ)
    (slow : (Γ : List Ty) → Exp Γ .f64 → Exp Γ τ) (he : e.hasFail = false)
    (hs : ∀ (Γ : List Ty) (y : Exp Γ .f64), y.hasFail = false → (slow Γ y).hasFail = false) :
    (tgQShellIR nf T e slow).hasFail = false :=
  qShellIR_nofail nf _ T _ e slow (by rw [qDivIR_nofail]; rfl) he hs

/-- The program `g` as a function `name` that SPMD code runs on its lanes together. -/
def wideIR (g : Fn1D) (name : String) {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["x"]) name .dontCare g.body (.tcons x .tnil)

theorem wideIR_eval (g : Fn1D) (name : String) {Γ : List Ty} (x : Exp Γ .f64) (ρ : Env Γ) :
    (wideIR g name x).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      g.run (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := rfl

/-- As `wideIR`, for an interval program. -/
def wideInIR (g : Fn1DI) (name : String) {Γ : List Ty} (x : Exp Γ .f64) :
    Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) (params := ["x"]) name .dontCare g.body (.tcons x .tnil)

theorem wideInIR_eval (g : Fn1DI) (name : String) {Γ : List Ty} (x : Exp Γ .f64) (ρ : Env Γ) :
    (wideInIR g name x).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((g.run (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).1,
        (g.run (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).2, ()) := rfl

/-- The ends of a function that is `g` at the poles and off the finite inputs. -/
theorem tg_ends_of {f g : Binary64 → Binary64} (hg : TgammaEnds64 g)
    (h : ∀ x, ¬(Fin64 x ∧ Reg (val x)) → f x = g x) : TgammaEnds64 f := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hg
  have nf : ∀ x : Binary64, ¬Fin64 x → f x = g x := fun x hx => h x fun c => hx c.1
  have z : ∀ x : Binary64, val x = 0 → f x = g x := fun x hx => h x fun c => c.2 0 (by
    rw [hx]; simp)
  have v0 : val (ExecFloat.Binary.ofNatBits 0 : Binary64) = 0 := by
    have := (of_decodes (w := 0) (q := 0) (by decide +kernel)).2
    rw [this]; simp
  have v1 : val (ExecFloat.Binary.ofNatBits 0x8000000000000000 : Binary64) = 0 := by
    have := (of_decodes (w := 0x8000000000000000) (q := 0) (by decide +kernel)).2
    rw [this]; simp
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, ?_, fun x fx n hn hv => ?_⟩
  · rw [nf x (sp64_nan_not_fin hx)]
    exact g1 x hx
  · rw [z _ v0]; exact g2
  · rw [z _ v1]; exact g3
  · rw [nf _ (by decide +kernel)]; exact g4
  · rw [nf _ (by decide +kernel)]; exact g5
  · rw [h x fun c => c.2 n hv]; exact g6 x fx n hn hv

end Mathri.Tgamma
