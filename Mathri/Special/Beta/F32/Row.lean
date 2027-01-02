/-
`mathri_betaf_p0` on small arguments (`rowFn`). With `a`, `b` finite and positive and `s = RN(a + b) <
    63/16`,

    B(a, b) = Γ(1 + a)·Γ(1 + b)·(1/Γ(1 + s))·s/(a·b)

in binary64. Each of the three factors is a polynomial of degree 7 in `h = y - k/8`, `k` the nearest
    integer
to `8y`, from a row of a table, by Estrin's scheme (`cellF`). Other arguments go to the function `old`.
-/
module

public import Mathri.IR
public import Mathri.F64.Cvt
public import Mathri.F32.Word

@[expose] public section

namespace Mathri.Special.Beta.F32

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The word of `1.5·2^49`: adding it rounds to a multiple of `1/8`. -/
def wShift : ℕ := 0x4308000000000000
/-- The word of `63/16`. -/
def wTop : ℕ := 0x400f800000000000

def maddF (fma : Bool) (a b c : Binary64) : Binary64 :=
  if fma then ExecFloat.Binary.fma a b c else a * b + c

def maddIR (fma : Bool) {Γ : List Ty} (a b c : Exp Γ .f64) : Exp Γ .f64 :=
  if fma then .fma64 a b c else .add64 (.mul64 a b) c

theorem maddIR_eval (fma : Bool) {Γ : List Ty} (a b c : Exp Γ .f64) (ρ : Env Γ) :
    (maddIR fma a b c).eval ρ = maddF fma (a.eval ρ) (b.eval ρ) (c.eval ρ) := by
  cases fma <;> rfl

/-- Estrin's scheme of degree 7. -/
def estF (fma : Bool) (c : ℕ → Binary64) (h h2 h4 : Binary64) : Binary64 :=
  maddF fma h4 (maddF fma h2 (maddF fma h (c 7) (c 6)) (maddF fma h (c 5) (c 4)))
    (maddF fma h2 (maddF fma h (c 3) (c 2)) (maddF fma h (c 1) (c 0)))

def estIR (fma : Bool) {Γ : List Ty} (c : ℕ → Exp Γ .f64) (h h2 h4 : Exp Γ .f64) : Exp Γ .f64 :=
  maddIR fma h4 (maddIR fma h2 (maddIR fma h (c 7) (c 6)) (maddIR fma h (c 5) (c 4)))
    (maddIR fma h2 (maddIR fma h (c 3) (c 2)) (maddIR fma h (c 1) (c 0)))

theorem estIR_eval (fma : Bool) {Γ : List Ty} (c : ℕ → Exp Γ .f64) (h h2 h4 : Exp Γ .f64) (ρ : Env Γ) :
    (estIR fma c h h2 h4).eval ρ = estF fma (fun j => (c j).eval ρ) (h.eval ρ) (h2.eval ρ) (h4.eval ρ) :=
        by
  simp only [estIR, estF, maddIR_eval]

/-- The coefficient `j` of the row that starts at `i`. -/
def coefF (ws : List ℕ) (i : BitVec 32) (j : ℕ) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    ((ws.map (BitVec.ofNat 64)).getD ((i + BitVec.ofNat 32 j).toNat % (ws.map (BitVec.ofNat 64)).length)
        0).toNat

/-- The polynomial of the row of `y`. -/
def cellF (fma : Bool) (ws : List ℕ) (y : Binary64) : Binary64 :=
  let z := y + f64w wShift
  let h := y - (z - f64w wShift)
  let i : BitVec 32 := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z)).setWidth 32 <<< 3
  estF fma (coefF ws i) h (h * h) (h * h * (h * h))

/-- `cellF` of the variable `Y`, with the table called `name`. -/
def cellIR (fma : Bool) (name : String) (ws : List ℕ) {Γ : List Ty} (Y : Var Γ .f64) : Exp Γ .f64 :=
  .let_ "z" (.add64 (.var Y) (.f64 wShift))
    (.let_ "h" (.sub64 (.var (.succ Y)) (.sub64 (v# 0) (.f64 wShift)))
      (.let_ "row" (.shl (.trunc (.bits64 (v# 1))) 3)
        (.let_ "h2" (.mul64 (v# 1) (v# 1))
          (.let_ "h4" (.mul64 (v# 0) (v# 0))
            (estIR fma (fun j => .ofBits64 (.table name (ws.map (BitVec.ofNat 64))
              (.iadd (v# 2) (.word (BitVec.ofNat 32 j))))) (v# 3) (v# 1) (v# 0))))))

theorem cellIR_eval (fma : Bool) (name : String) (ws : List ℕ) {Γ : List Ty} (Y : Var Γ .f64) (ρ : Env Γ)
    :
    (cellIR fma name ws Y).eval ρ = cellF fma ws (ρ.get Y) := by
  cases fma <;> rfl

/-- The product, in the context `[s, y, x, …]`. -/
def prodF (fma : Bool) (gw rw : List ℕ) (x y s : Binary64) : Binary32 :=
  rndF (cellF fma gw x * cellF fma gw y * (cellF fma rw s * (s / (x * y))))

def prodIR (fma : Bool) (gw rw : List ℕ) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f32 :=
  .note (.rem "Gamma(1 + x), Gamma(1 + y) and 1/Gamma(1 + s), each a polynomial in h = v - k/8, k nearest
      to 8v") <|
  .let_ "ga" (cellIR fma "betaf_gamma" gw (.succ (.succ .zero)))
    (.let_ "gb" (cellIR fma "betaf_gamma" gw (.succ (.succ .zero)))
      (.let_ "rs" (cellIR fma "betaf_rgamma" rw (.succ (.succ .zero)))
        (.note (.rem "B(x, y) = Gamma(1 + x) Gamma(1 + y) / Gamma(1 + s) * s / (x y)") <|
        (.rnd (.mul64 (.mul64 (v# 2) (v# 1))
          (.mul64 (v# 0) (.div64 (v# 3) (.mul64 (v# 5) (v# 4)))))))))

theorem prodIR_eval (fma : Bool) (gw rw : List ℕ) {Γ : List Ty} (x y s : Binary64) (ρ : Env Γ) :
    (prodIR fma gw rw).eval (.cons s (.cons y (.cons x ρ))) = prodF fma gw rw x y s := by
  unfold prodIR prodF
  simp only [Exp.eval, Exp.evalP, Env.get]
  simp only [← Exp.eval.eq_def]
  cases fma <;> rfl

/-- Both words are those of positive finite numbers, and the sum is below `63/16`. -/
def smallW (ua ub : BitVec 32) (s : Binary64) : Bool :=
  if ua - 1 < 0x7f7fffff#32 then
    (if ub - 1 < 0x7f7fffff#32 then decide (s < d64 wTop) else false)
  else false

def smallIR : Exp [.f64, .f64, .f64, .u32, .u32, .f32, .f32] .bool :=
  .ite (.ult (.isub (v# 4) (.word (1#32))) (.word (0x7f7fffff#32)))
    (.ite (.ult (.isub (v# 3) (.word (1#32))) (.word (0x7f7fffff#32)))
      (.lt64 (v# 0) (.f64 wTop)) (.bconst false))
    (.bconst false)

/-- The program: `prodF` where `smallW`, else the body of `old`, as the C function `rest`. -/
def rowFn (fma : Bool) (gw rw : List ℕ) (name rest : String) (old : Fn2) : Fn2 :=
  ⟨name,
    .let_ "" (.bits (v# 1)) (.let_ "" (.bits (v# 1))
      (.let_ "x" (.ext (v# 3)) (.let_ "y" (.ext (v# 3))
        (.let_ "s" (.add64 (v# 1) (v# 0))
          (.note (.rem "x and y positive and finite with x + y < 63/16; the rest is the program by
              tgamma") <|
          .ite (.expect smallIR true) (prodIR fma gw rw)
            (.call (ps := [.f32, .f32]) rest .cold old.body
              (.tcons (v# 6) (.tcons (v# 5) .tnil)) (params := ["a", "b"])))))))⟩

theorem rowFn_run (fma : Bool) (gw rw : List ℕ) (name rest : String) (old : Fn2) (a b : Binary32) :
    (rowFn fma gw rw name rest old).run a b =
      if smallW (F32.wordOf a) (F32.wordOf b) (extF a + extF b) = true
      then prodF fma gw rw (extF a) (extF b) (extF a + extF b) else old.run a b := by
  have e := prodIR_eval fma gw rw (Γ := [.u32, .u32, .f32, .f32]) (extF a) (extF b) (extF a + extF b)
    (.cons (F32.wordOf b) (.cons (F32.wordOf a) (.cons b (.cons a .nil))))
  have c : smallIR.eval (.cons (extF a + extF b) (.cons (extF b) (.cons (extF a)
      (.cons (F32.wordOf b) (.cons (F32.wordOf a) (.cons b (.cons a .nil))))))) =
      smallW (F32.wordOf a) (F32.wordOf b) (extF a + extF b) := by
    unfold smallIR smallW
    simp only [Exp.eval, Exp.evalP, Env.get, decide_eq_true_eq, BitVec.lt_def]
    rfl
  rw [← e, ← c]
  rfl

end Mathri.Special.Beta.F32
