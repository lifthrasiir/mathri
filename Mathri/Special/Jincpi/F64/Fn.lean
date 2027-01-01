/-
The binary64 `jincpi` as a MathriIR program (`jFn`), with FMA or without, and its value `jM` (`Range.lean`):

    |x| < 255/16:        J_1(πx) by the row nearest to 8|x|, times (2/π)/|x|; 1 below 2^-28
    from there on:       (2√2/π²)·x^(-3/2)·M·sin(πx + P + 7π/4), out of line, with an exact reduction; next to a zero in a longer path
    from 2^55 on:        -(2/π²)·x^(-3/2), with FMA
-/
module

public import Mathri.Special.Jincpi.F64.Range
public import Mathri.Special.Jincpi.F64.BigIR
public import Mathri.Special.BesselJ.F64.FarFn
public import Mathri.Special.BesselJ.F64.RowIR
import Mathri.F64.Word
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Special.Jincpi.F64

open Mathri.IR Mathri.F64 Mathri.Sin Mathri.NoFma Mathri.Special.F64 Mathri.Special.Beta.F64 Mathri.Special.BesselI.F64
  Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 Mathri.Special.BesselJ.F32 Mathri.Special.BesselJ.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (nm)
open Mathri.Special.Logaddexp.F64 (t2sIR t2sIR_eval)

/-! ## The constants as words -/

def nkH : ℕ := 0x3fd25751e5614413
def nkL : ℕ := 0xbc76213a285b8094
def ntH : ℕ := 0x3fe45f306dc9c883
def ntL : ℕ := 0xbc86b01ec5417056
def nOne : ℕ := 0x3ff0000000000000

/-! ## The rows -/

/-- `outJ`, on `[k, s, l, h, r, a]`: the pair `(s, k)` is in order. -/
def outIR (b : Bool) : Exp [.f64, .f64, .f64, .f64, .u32, .f64] .f64 :=
  .note (.rem "Times 2/(pi*a) as a pair (q, m), rounded once.") <|
  .let_ "y" (.div64 (.f64 nOne) (v# 5)) <|
  .let_ "q" (.mul64 (.f64 ntH) (v# 0)) <|
  .let_ "m" (.mul64 (.add64 (rsEIR b (v# 0) (v# 7) (.f64 ntH)) (.f64 ntL)) (v# 1)) <|
  -- [m, q, y, k, s, …]
  .let_ "p" (.mul64 (v# 1) (v# 4)) <|
  .add64 (v# 0) (.add64 (mulEIR b (v# 2) (v# 5) (v# 0)) (maIR b (v# 2) (v# 4) (.mul64 (v# 1) (v# 5))))

theorem outIR_eval (b : Bool) (k s l h a : Binary64) (r : BitVec 32) (hW : t2s h l = (s, k)) :
    (outIR b).evalP rw32 (.cons k (.cons s (.cons l (.cons h (.cons (t := .u32) r (.cons a .nil)))))) = outJ b a (h, l) := by
  unfold outIR outJ prodJ divP
  dsimp only
  rw [hW, note_ev, let_ev, let_ev, let_ev, let_ev]
  simp only [Exp.evalP, rsEIR_ev, mulEIR_eval, maIR_ev, Env.get]
  rfl

/-- `rowJ`, on `[a]`. -/
def rowIR (b : Bool) : Exp [.f64] .f64 :=
  .note (.rem "|x| < 255/16: J1(pi*a) by the row of the center nearest to a, in steps of 1/8.") <|
  .let_ "r" (.trunc (.bits64 (.add64 (v# 0) (.f64 wIx)))) <|
  unpP ["h", "l"] (rowCall "jincpi" b "" Data.T (v# 1) (v# 0)) <|
  unpP ["s", "k"] (t2sIR (v# 1) (v# 0)) (outIR b)

theorem T_len : Data.T.length = 2048 := by decide +kernel

theorem rowIR_eval (b : Bool) (a : Binary64) : (rowIR b).evalP rw32 (.cons a .nil) = rowJ b a := by
  unfold rowIR rowJ
  rw [note_ev, let_ev]
  have h1 := rowCall_eval (Γ := [.u32, .f64]) "jincpi" b "" T_len (v# 1) (v# 0) (.cons (t := .u32) (ixR a) (.cons a .nil))
  change _ = tP (BesselJ.F64.rowV b Data.T ((ixR a).toNat % 128) a) at h1
  refine (unpP_ev _ _ _ _ h1).trans ?_
  generalize BesselJ.F64.rowV b Data.T ((ixR a).toNat % 128) a = W
  obtain ⟨h, l⟩ := W
  have h2 := t2sIR_eval (Γ := [.f64, .f64, .u32, .f64]) (v# 1) (v# 0) rw32 (.cons l (.cons h (.cons (t := .u32) (ixR a) (.cons a .nil))))
  change _ = tP (t2s h l) at h2
  generalize hp : t2s h l = p at h2
  obtain ⟨s, k⟩ := p
  exact (unpP_ev _ _ _ _ h2).trans (outIR_eval b k s l h a (ixR a) hp)

section
variable {Γ : List Ty}

/-! ## The reduction -/

/-- `redJ`: `128a + 224` as the index and the chunks of the fraction. -/
def redIR (u : Var Γ .u64) : Exp Γ (.tup [.u32, .u64, .u64, .u64]) :=
  .note (.rem "The reduction is exact: 128*a + 224 in units of 2^-56, modulo 256. The index is the nearest integer, the rest a fraction.") <|
  .let_ "s" (.isub (.shr (.var u) 52) (.word 1012#64)) <|
  .let_ "m" (.iadd (.and (.var u.succ) (.word 0xfffffffffffff#64)) (.word 0x10000000000000#64)) <|
  .let_ "w" (.shlv (v# 0) (v# 1)) <|
  .let_ "f" (.ite (.ult (v# 2) (.word 64#64)) (v# 0) (.word 0#64)) <|
  .let_ "G" (.iadd (.iadd (v# 0) (.word (BitVec.ofNat 64 (224 * 2 ^ 56)))) (.word 0x80000000000000#64)) <|
  .tcons (.trunc (.shr (v# 0) 56)) (.tcons (.shr (.shl (v# 0) 8) 11) (.tcons (.iadd (.shl (.and (v# 0) (.word 7#64)) 49) (.word 0#64)) (.tcons (.word 0#64) .tnil)))

set_option maxRecDepth 100000 in
theorem redIR_eval (u : Var Γ .u64) (ρ : Env Γ) {x : Binary64} (h : ρ.get u = BesselJ.F64.wd x) :
    (redIR u).evalP rw32 ρ = ((redJ x).1, (redJ x).2.1, (redJ x).2.2.1, (redJ x).2.2.2, ()) := by
  unfold redJ
  rw [← h]
  generalize hA : BitVec.ofNat 64 (224 * 2 ^ 56) = A
  unfold redIR piC d1Chunks
  rw [hA]
  rfl

/-- `redF`. -/
def fracIR (b : Bool) (n : Var Γ .u64) : Exp Γ (.tup [.f64, .f64]) :=
  .note (.rem "The fraction f in [-1/2, 1/2), times pi/128 as a pair.") <|
  .let_ "f" (.add64 (.mul64 (.cvt64 (.var n)) (.f64 wT53)) (.f64 wNH)) <|
  if b then
    .let_ "rh" (.mul64 (v# 0) (.f64 wPCH)) <|
    .tcons (v# 0) (.tcons (.add64 (.fma64 (v# 1) (.f64 wPCH) (.neg64 (v# 0))) (.mul64 (v# 1) (.f64 wP2))) .tnil)
  else
    .let_ "fh" (.ofBits64 (.shl (.shr (.bits64 (v# 0)) 26) 26)) <|
    .let_ "a" (.mul64 (v# 0) (.f64 wQ1)) <|
    .let_ "c" (.add64 (.mul64 (.sub64 (v# 2) (v# 1)) (.f64 wQ1)) (.mul64 (v# 2) (.f64 wQ2))) <|
    .let_ "rh" (.add64 (v# 1) (v# 0)) <|
    .tcons (v# 0) (.tcons (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)) .tnil)

theorem fracIR_eval (b : Bool) (n : Var Γ .u64) (ρ : Env Γ) {n2 : BitVec 64} (h : ρ.get n = n2) :
    (fracIR b n).evalP rw32 ρ = tP (redF b n2) := by
  subst h
  cases b
  · unfold fracIR redF
    simp only [Bool.false_eq_true, ite_false]
    rw [note_ev, let_ev, let_ev, let_ev, let_ev, let_ev]
    rfl
  · unfold fracIR redF
    simp only [ite_true]
    rw [note_ev, let_ev, let_ev]
    rfl

/-! ## The amplitude -/

/-- `ampJ`, `T = Y²`. -/
def ampJIR (b : Bool) (T y B : Var Γ .f64) (K : Var Γ .u64) (h k : Var Γ .f64) : Exp Γ .f64 :=
  .note (.rem "The amplitude 2*sqrt(2)/pi^2*(1 + T*b(T)) over B*sqrt(B), times the sine, times 2^-3k.") <|
  .let_ "b" (.let_ "t" (.var T) (estT b FarData.btJ)) <|
  .let_ "al" (maIR b (.f64 nkH) (.mul64 (.var T.succ) (v# 0)) (.f64 nkL)) <|
  .let_ "q" (.mul64 (.f64 nkH) (.var y.succ.succ)) <|
  .let_ "m" (.mul64 (.add64 (rsEIR b (v# 0) (.var B.succ.succ.succ) (.f64 nkH)) (v# 1)) (.var y.succ.succ.succ)) <|
  unpP ["p", "l"] (rootIR b (.var B.succ.succ.succ.succ) (.var y.succ.succ.succ.succ) (v# 1) (v# 0)) <|
  .let_ "v" (farVC b (v# 1) (v# 0) (.var h.succ.succ.succ.succ.succ.succ) (.var k.succ.succ.succ.succ.succ.succ)) <|
  .mul64 (.ofBits64 (.isub (.bits64 (v# 0)) (.shr (.var K.succ.succ.succ.succ.succ.succ.succ) 1)))
    (.ofBits64 (.isub (.word (BitVec.ofNat 64 ((1023 + 0) * 2 ^ 52))) (.var K.succ.succ.succ.succ.succ.succ.succ)))

/-- `ampJ` from the scaling. -/
def ampX (b : Bool) (T y B : Binary64) (K : BitVec 64) (W : Binary64 × Binary64) : Binary64 :=
  dnJ (farV b (ampF b B y (divP b B y kH (ampC b kH kL FarData.btJ T)).1 (divP b B y kH (ampC b kH kL FarData.btJ T)).2) W) K

theorem ampJIR_eval (b : Bool) (T y B : Var Γ .f64) (K : Var Γ .u64) (h k : Var Γ .f64) (ρ : Env Γ) {T' y' B' : Binary64} {K' : BitVec 64}
    {W : Binary64 × Binary64} (h1 : ρ.get T = T') (h2 : ρ.get y = y') (h3 : ρ.get B = B') (h4 : ρ.get K = K') (h5 : ρ.get h = W.1) (h6 : ρ.get k = W.2) :
    (ampJIR b T y B K h k).evalP rw32 ρ = ampX b T' y' B' K' W := by
  subst h1 h2 h3 h4
  obtain ⟨w1, w2⟩ := W
  dsimp only at h5 h6
  subst h5 h6
  unfold ampJIR
  simp only [note_ev, let_ev, estT_eval, maIR_ev]
  rw [unpP_ev _ _ _ _ (rootIR_eval b _ _ _ _ _), let_ev, farVC_eval]
  simp only [Exp.evalP, rsEIR_ev, Env.get]
  rfl

end

/-! ## Next to a zero -/

/-- `coldJ` from the scaling, on `[y', T, Y, e, y, B, K, u, a]`. -/
def coldU (b : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64] .f64 :=
  unpC (redIR Var.zero.succ.succ.succ.succ.succ.succ.succ) <|
  -- [n0, n1, n2, i, ye, T, Y, e, y, B, K, u, a]
  unpP ["s", "t"] (coldCIR b ColdData.cJ Var.zero.succ.succ.succ Var.zero.succ.succ Var.zero.succ Var.zero
    Var.zero.succ.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ) <|
  -- [t, s, n0, n1, n2, i, ye, T, Y, e, y, B, K, …]
  ampJIR b Var.zero.succ.succ.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
    Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
    Var.zero.succ Var.zero

theorem coldU_eval (b : Bool) (z T Y e y B x : Binary64) (K u : BitVec 64) (hu : u = BesselJ.F64.wd x) :
    (coldU b).evalP rw32 (.cons z (.cons T (.cons Y (.cons e (.cons y (.cons B (.cons (t := .u64) K (.cons (t := .u64) u (.cons x .nil))))))))) =
      ampX b T y B K (coldC b ColdData.cJ (redJ x) (Y, z)) := by
  have h1 := redIR_eval (Γ := [.f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64]) Var.zero.succ.succ.succ.succ.succ.succ.succ
    (.cons z (.cons T (.cons Y (.cons e (.cons y (.cons B (.cons (t := .u64) K (.cons (t := .u64) u (.cons x .nil))))))))) (x := x) hu
  generalize redJ x = c at *
  obtain ⟨i, n2, n1, n0⟩ := c
  refine (unpC_ev _ _ _ (c := (i, n2, n1, n0)) h1).trans ?_
  have h2 := coldCIR_eval (Γ := [.u64, .u64, .u64, .u32, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64]) b ColdData.cJ Var.zero.succ.succ.succ
    Var.zero.succ.succ Var.zero.succ Var.zero Var.zero.succ.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ
    (.cons (t := .u64) n0 (.cons (t := .u64) n1 (.cons (t := .u64) n2 (.cons (t := .u32) i (.cons z (.cons T (.cons Y (.cons e
      (.cons y (.cons B (.cons (t := .u64) K (.cons (t := .u64) u (.cons x .nil)))))))))))))
    (i' := i) (a2 := n2) (a1 := n1) (a0 := n0) (y := Y) (y' := z) rfl rfl rfl rfl rfl rfl
  generalize coldC b ColdData.cJ (i, n2, n1, n0) (Y, z) = W at *
  have h3 := ampJIR_eval (Γ := [.f64, .f64, .u64, .u64, .u64, .u32, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64]) b
    Var.zero.succ.succ.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
    Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ Var.zero.succ Var.zero
    (.cons W.2 (.cons W.1 (.cons (t := .u64) n0 (.cons (t := .u64) n1 (.cons (t := .u64) n2 (.cons (t := .u32) i (.cons z (.cons T
      (.cons Y (.cons e (.cons y (.cons B (.cons (t := .u64) K (.cons (t := .u64) u (.cons x .nil)))))))))))))))
    (T' := T) (y' := y) (B' := B) (K' := K) (W := W) rfl rfl rfl rfl rfl rfl
  exact (unpP_ev (Γ := [.u64, .u64, .u64, .u32, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64]) ["s", "t"] _ _ _ (p := W) h2).trans h3

/-- `coldJ` from the scaling of `a`, on `[Y, e, y, B, K, u, a]`. -/
def coldT (b : Bool) : Exp [.f64, .f64, .f64, .f64, .u64, .u64, .f64] .f64 :=
  .let_ "T" (.mul64 (v# 0) (v# 0)) <| .let_ "ye" (.mul64 (v# 1) (v# 2)) (coldU b)

theorem coldT_eval (b : Bool) (Y e y B x : Binary64) (K : BitVec 64) :
    (coldT b).evalP rw32 (.cons Y (.cons e (.cons y (.cons B (.cons (t := .u64) K (.cons (t := .u64) (BesselJ.F64.wd x) (.cons x .nil))))))) =
      ampX b (Y * Y) y B K (coldC b ColdData.cJ (redJ x) (Y, Y * e)) :=
  coldU_eval b (Y * e) (Y * Y) Y e y B x K _ rfl

/-- `coldJ`, on `[a]`. -/
def coldB (b : Bool) : Exp [.f64] .f64 :=
  .note (.rem "Next to a zero of the sine: its argument as a pair to about 2^-107.") <| scIR b 3 (v# 0) (coldT b)

theorem coldB_eval (b : Bool) (x : Binary64) : (coldB b).evalP rw32 (.cons x .nil) = coldJ b x := by
  unfold coldB
  rw [note_ev, scIR_eval b 3 _ _ _ (X := x) rfl, coldT_eval]
  delta coldJ ampX ampJ yJ
  with_reducible rfl

/-! ## The fast path -/

/-- `farJ` from the reduction, on `[i, n0, n1, n2, i', T, Y, e, y, B, K, u, a]`. -/
def farU (b : Bool) : Exp [.u64, .u64, .u64, .u32, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64] .f64 :=
  unpP ["f", "g"] (phV b FarData.c0J FarData.clJ FarData.phJ Var.zero.succ.succ.succ.succ Var.zero.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ.succ.succ) <|
  -- [g, f, n0, n1, n2, i, T, …]
  unpP ["rh", "rl"] (fracIR b Var.zero.succ.succ.succ.succ) <|
  -- [rl, rh, g, f, n0, n1, n2, i, T, …]
  unpP ["s", "t"] (wavC b (v# 7) (v# 1) (v# 0) (v# 3) (v# 2)) <|
  -- [t, s, rl, rh, g, f, n0, n1, n2, i, T, Y, e, y, B, K, …]
  ampJIR b Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
    Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
    Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ Var.zero.succ Var.zero

theorem farU_eval (b : Bool) (T Y e y B x : Binary64) (K u n0 n1 n2 : BitVec 64) (i : BitVec 32) (hi : i.toNat < 256) (hT : T = Y * Y) :
    (farU b).evalP rw32 (.cons (t := .u64) n0 (.cons (t := .u64) n1 (.cons (t := .u64) n2 (.cons (t := .u32) i (.cons T (.cons Y (.cons e (.cons y (.cons B
      (.cons (t := .u64) K (.cons (t := .u64) u (.cons x .nil)))))))))))) =
      ampX b T y B K (wavF b i.toNat (redF b n2).1 (redF b n2).2 (phF b (d64 FarData.c0J) (d64 FarData.clJ) FarData.phJ Y e).1
        (phF b (d64 FarData.c0J) (d64 FarData.clJ) FarData.phJ Y e).2) := by
  have h1 := phV_eval (Γ := [.u64, .u64, .u64, .u32, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64]) b FarData.c0J FarData.clJ FarData.phJ
    Var.zero.succ.succ.succ.succ Var.zero.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ.succ.succ
    (.cons (t := .u64) n0 (.cons (t := .u64) n1 (.cons (t := .u64) n2 (.cons (t := .u32) i (.cons T (.cons Y (.cons e (.cons y (.cons B
      (.cons (t := .u64) K (.cons (t := .u64) u (.cons x .nil)))))))))))) (Y' := Y) (e' := e) hT rfl rfl
  generalize phF b (d64 FarData.c0J) (d64 FarData.clJ) FarData.phJ Y e = F at *
  obtain ⟨f, g⟩ := F
  have h2 := fracIR_eval (Γ := [.f64, .f64, .u64, .u64, .u64, .u32, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64]) b Var.zero.succ.succ.succ.succ
    (.cons g (.cons f (.cons (t := .u64) n0 (.cons (t := .u64) n1 (.cons (t := .u64) n2 (.cons (t := .u32) i (.cons T (.cons Y (.cons e (.cons y (.cons B
      (.cons (t := .u64) K (.cons (t := .u64) u (.cons x .nil)))))))))))))) (n2 := n2) rfl
  generalize redF b n2 = r at *
  obtain ⟨h, l⟩ := r
  have h3 := wavV_eval (Γ := [.f64, .f64, .f64, .f64, .u64, .u64, .u64, .u32, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64]) b
    Var.zero.succ.succ.succ.succ.succ.succ.succ Var.zero.succ Var.zero Var.zero.succ.succ.succ Var.zero.succ.succ
    (.cons l (.cons h (.cons g (.cons f (.cons (t := .u64) n0 (.cons (t := .u64) n1 (.cons (t := .u64) n2 (.cons (t := .u32) i (.cons T (.cons Y (.cons e
      (.cons y (.cons B (.cons (t := .u64) K (.cons (t := .u64) u (.cons x .nil)))))))))))))))) (i' := i) (h' := h) (l' := l) (W := (f, g)) hi rfl rfl rfl rfl rfl
  generalize wavF b i.toNat (h, l).1 (h, l).2 (f, g).1 (f, g).2 = W at *
  obtain ⟨s, t⟩ := W
  have h4 := ampJIR_eval (Γ := [.f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .u64, .u32, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64]) b
    Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
    Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
    Var.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ Var.zero.succ Var.zero
    (.cons t (.cons s (.cons l (.cons h (.cons g (.cons f (.cons (t := .u64) n0 (.cons (t := .u64) n1 (.cons (t := .u64) n2 (.cons (t := .u32) i (.cons T (.cons Y (.cons e
      (.cons y (.cons B (.cons (t := .u64) K (.cons (t := .u64) u (.cons x .nil))))))))))))))))))
    (T' := T) (y' := y) (B' := B) (K' := K) (W := (s, t)) rfl rfl rfl rfl rfl rfl
  exact (unpP_ev _ _ _ _ (p := (f, g)) h1).trans ((unpP_ev _ _ _ _ (p := (h, l)) h2).trans ((unpP_ev _ _ _ _ (p := (s, t)) h3).trans h4))

/-- A function of `a` as a call. -/
def callA (name : String) (h : Inline) (e : Exp [.f64] .f64) {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["a"]) name h e (.tcons a .tnil)

theorem callA_eval (name : String) (h : Inline) (e : Exp [.f64] .f64) {Γ : List Ty} (a : Exp Γ .f64) (ρ : Env Γ) :
    (callA name h e a).evalP rw32 ρ = e.evalP rw32 (.cons (a.evalP rw32 ρ) .nil) := rfl

/-- `farA` from the scaling, on `[Y, e, y, B, K, u, a]`. -/
def farT (b : Bool) : Exp [.f64, .f64, .f64, .f64, .u64, .u64, .f64] .f64 :=
  .let_ "T" (.mul64 (v# 0) (v# 0)) <|
  unpC (redIR Var.zero.succ.succ.succ.succ.succ.succ) <|
  -- [n0, n1, n2, i, T, Y, e, y, B, K, u, a]
  .note (.rem "\nNext to the multiples of pi, where the sine is small, another function goes on.") <|
  .ite (.expect (.eq (.and (v# 3) (.word 127#32)) (.word 0#32)) false) (callA (nm b "jincpi_far_zero") .cold (coldB b) (v# 11)) (farU b)

theorem farT_eval (b : Bool) (Y e y B x : Binary64) (K : BitVec 64) :
    (farT b).evalP rw32 (.cons Y (.cons e (.cons y (.cons B (.cons (t := .u64) K (.cons (t := .u64) (BesselJ.F64.wd x) (.cons x .nil))))))) =
      if (redJ x).1.toNat % 128 = 0 then coldJ b x else
        ampX b (Y * Y) y B K (wavF b (redJ x).1.toNat (redF b (redJ x).2.1).1 (redF b (redJ x).2.1).2
          (phF b (d64 FarData.c0J) (d64 FarData.clJ) FarData.phJ Y e).1 (phF b (d64 FarData.c0J) (d64 FarData.clJ) FarData.phJ Y e).2) := by
  have hl : (redJ x).1.toNat < 256 := (chunks_spec 0#64 0#64 _).1
  generalize hT : Y * Y = T
  have h1 := redIR_eval (Γ := [.f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64]) Var.zero.succ.succ.succ.succ.succ.succ
    (.cons T (.cons Y (.cons e (.cons y (.cons B (.cons (t := .u64) K (.cons (t := .u64) (BesselJ.F64.wd x) (.cons x .nil)))))))) (x := x) rfl
  generalize BesselJ.F64.wd x = u at *
  generalize redJ x = c at *
  obtain ⟨i, n2, n1, n0⟩ := c
  dsimp only at *
  have h7 : (i &&& 127#32 = 0#32) = (i.toNat % 128 = 0) := by
    rw [BitVec.toNat_eq, BitVec.toNat_and _ 127#32, show (127#32).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; rfl
  have hU := farU_eval b T Y e y B x K u n0 n1 n2 i hl hT.symm
  have hC := (callA_eval (nm b "jincpi_far_zero") .cold (coldB b) (Γ := [.u64, .u64, .u64, .u32, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64]) (v# 11)
    (.cons (t := .u64) n0 (.cons (t := .u64) n1 (.cons (t := .u64) n2 (.cons (t := .u32) i (.cons T (.cons Y (.cons e (.cons y (.cons B
      (.cons (t := .u64) K (.cons (t := .u64) u (.cons x .nil))))))))))))).trans (coldB_eval b x)
  subst hT
  unfold farT
  rw [let_ev]
  refine (unpC_ev _ _ _ (c := (i, n2, n1, n0)) h1).trans ?_
  refine (note_ev _ _).trans ((iteq_ev _ _ _ _ _ _).trans ?_)
  exact if_congr (iff_of_eq h7) hC hU

/-- `farA`, on `[a]`. -/
def farB (b : Bool) : Exp [.f64] .f64 :=
  .note (.rem "a >= 255/16: C*a^(-3/2)*M(a)*sin(pi*a + P(a) + 7*pi/4), M the modulus and P the phase of J1(pi*a).") <|
  scIR b 3 (v# 0) (farT b)

theorem farB_eval (b : Bool) (x : Binary64) : (farB b).evalP rw32 (.cons x .nil) = farA b x := by
  unfold farB
  rw [note_ev, scIR_eval b 3 _ _ _ (X := x) rfl]
  refine (farT_eval b _ _ _ _ x _).trans ?_
  delta farA farJ phJ ampX ampJ c0J clJ
  with_reducible rfl

/-! ## The function -/

/-- `jincpi`, on `[|x|, its word, x]`. -/
def jBody (b : Bool) : Exp [.f64, .u64, .f64] .f64 :=
  .ite (.ult (v# 1) (.word wFar))
    (.let_ "r" (.call (ps := [.f64]) (params := ["a"]) (nm b "jincpi_near") .hot (rowIR b) (.tcons (v# 0) .tnil)) <|
      .note (.rem "1 below 2^-28.") <| .ite (.ult (v# 2) (.word w28)) (.f64 nOne) (v# 0))
    (.ite (.expect (.ult (v# 1) (.word wInfJ)) true)
        (if b then .ite (.ult (v# 1) (.word wBig)) (callA "jincpi_far" .dontCare (farB b) (v# 0)) (callA "jincpi_huge" .hot (bigIR false) (v# 0))
          else callA (nm b "jincpi_far") .dontCare (farB b) (v# 0))
      (.note (.rem "+0 at infinity, NaN at NaN.") <| .ite (.ult (.word wInfJ) (v# 1)) (.ofBits64 (.word 0x7ff8000000000000#64)) (.f64 0)))

/-- `jincpi`. -/
def jFn (b : Bool) (name : String) : Fn1D := ⟨name,
  .let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) <| .let_ "a" (.ofBits64 (v# 0)) (jBody b)⟩

private theorem ult_ev {Γ : List Ty} {t : Ty} (a c : Exp Γ .u64) (p q : Exp Γ t) (ρ : Env Γ) :
    (Exp.ite (.ult a c) p q).evalP rw32 ρ = if (a.evalP rw32 ρ : BitVec 64).toNat < (c.evalP rw32 ρ : BitVec 64).toNat then p.evalP rw32 ρ else q.evalP rw32 ρ := by
  simp only [Exp.evalP, decide_eq_true_eq]

private theorem ultx_ev {Γ : List Ty} {t : Ty} (a c : Exp Γ .u64) (v : Bool) (p q : Exp Γ t) (ρ : Env Γ) :
    (Exp.ite (.expect (.ult a c) v) p q).evalP rw32 ρ = if (a.evalP rw32 ρ : BitVec 64).toNat < (c.evalP rw32 ρ : BitVec 64).toNat then p.evalP rw32 ρ else q.evalP rw32 ρ := by
  simp only [Exp.evalP, decide_eq_true_eq]

private theorem ends_ev (u : BitVec 64) (a x : Binary64) :
    (Exp.ite (.ult (.word wInfJ) (v# 1)) (.ofBits64 (.word 0x7ff8000000000000#64)) (.f64 0) : Exp [.f64, .u64, .f64] .f64).evalP rw32
      (.cons a (.cons (t := .u64) u (.cons x .nil))) =
      if wInfJ.toNat < u.toNat then ExecFloat.Binary.ofNatBits 0x7ff8000000000000 else ExecFloat.Binary.ofNatBits 0 :=
  ult_ev _ _ _ _ _

private theorem near_ev (b : Bool) (u : BitVec 64) (a x : Binary64) :
    (Exp.call (ps := [.f64]) (params := ["a"]) (nm b "jincpi_near") .hot (rowIR b) (.tcons (v# 0) .tnil) : Exp [.f64, .u64, .f64] .f64).evalP rw32
      (.cons a (.cons (t := .u64) u (.cons x .nil))) = rowJ b a := rowIR_eval b a

private theorem tiny_ev (r a x : Binary64) (u : BitVec 64) :
    (Exp.ite (.ult (v# 2) (.word w28)) (.f64 nOne) (v# 0) : Exp [.f64, .f64, .u64, .f64] .f64).evalP rw32
      (.cons r (.cons a (.cons (t := .u64) u (.cons x .nil)))) =
      if u.toNat < w28.toNat then ExecFloat.Binary.ofNatBits 0x3ff0000000000000 else r :=
  ult_ev _ _ _ _ _

private theorem jBody_ev (b : Bool) (u : BitVec 64) (a x : Binary64) :
    (jBody b).evalP rw32 (.cons a (.cons (t := .u64) u (.cons x .nil))) =
      if u.toNat < wFar.toNat then if u.toNat < w28.toNat then ExecFloat.Binary.ofNatBits 0x3ff0000000000000 else rowJ b a
      else if u.toNat < wInfJ.toNat then if b = true ∧ ¬ u.toNat < wBig.toNat then bigR a else farA b a
      else if wInfJ.toNat < u.toNat then ExecFloat.Binary.ofNatBits 0x7ff8000000000000 else ExecFloat.Binary.ofNatBits 0 := by
  unfold jBody
  refine (ult_ev _ _ _ _ _).trans (ite_congr rfl (fun _ => ?_) fun _ => (ultx_ev _ _ _ _ _ _).trans (ite_congr rfl (fun _ => ?_) fun _ => ?_))
  · rw [let_ev, note_ev]
    rw [near_ev]
    exact tiny_ev _ _ _ _
  · cases b
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right fun h => Bool.false_ne_true h.1]
      exact farB_eval false a
    · rw [ite_eq_left rfl]
      have h1 : (callA "jincpi_far" .dontCare (farB true) (v# 0) : Exp [.f64, .u64, .f64] .f64).evalP rw32 (.cons a (.cons (t := .u64) u (.cons x .nil))) = farA true a :=
        farB_eval true a
      have h2 : (callA "jincpi_huge" .hot (bigIR false) (v# 0) : Exp [.f64, .u64, .f64] .f64).evalP rw32 (.cons a (.cons (t := .u64) u (.cons x .nil))) = bigR a :=
        bigIR_rn a
      refine ((ult_ev _ _ _ _ _).trans (if_congr Iff.rfl h1 h2)).trans ?_
      change (if u.toNat < wBig.toNat then farA true a else bigR a) = _
      by_cases h : u.toNat < wBig.toNat <;> simp [h]
  · exact (note_ev _ _).trans (ends_ev _ _ _)

theorem jFn_run (b : Bool) (name : String) (x : Binary64) : (jFn b name).run x = jM b x := by
  have ha : (ExecFloat.Binary.ofNatBits (Pair.wAbs x).toNat : Binary64) = ExecFloat.Binary.abs x := by
    rw [Pair.wAbs_toNat, ← abs_eq_word]
  refine Eq.trans ?_ (jBody_ev b (Pair.wAbs x) (ExecFloat.Binary.abs x) x)
  rw [← ha]
  rfl

theorem jFn_sound (b : Bool) (name : String) : Spec64 (jFn b name).run 0 := by
  rw [show (jFn b name).run = jM b from funext (jFn_run b name)]; exact j_sound b

end Mathri.Special.Jincpi.F64
