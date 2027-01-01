/-
`hypot_in` with FMA whose far and near pairs of any magnitude need no cold call (`Mathri.Hypot.F64.Wide` for the
interval version). With `h >= l` the words of `|x|`, `|y|`:

* `h` more than 27 exponents above `l`: `[h, h⁺]`, or `[h, h]` for `l = 0` (`Mathri.Hypot.F64.far_encl`);
* `h` in the middle of the range: the ends of `Mathri.Hypot.F64.nEnds` on `x`, `y`, if they are neighbours;
* `h` in the rest of `[2^-962, 2^1022)`: the same on both scaled by `2^-600`, `1` or `2^600`, scaled back exactly;
* else, and where the ends are not neighbours: the program with a table, called cold.

`sFn` tests in this order, for scalar code. `vFn`, for the SPMD versions, tests first for near pairs in the middle of
the range, which typical lanes all are.
-/
module

public import Mathri.Hypot.F64.WideFn
public import Mathri.Hypot.F64.IN.Quick
public import Mathri.Hypot.F64.IN.Fast
import Mathri.Hypot.F64.WideInst
import Mathri.Hypot.F64.AnyMode.Spec
import Mathri.Hypot.F64.AnyMode.Root
import Mathri.Hypot.F64.AnyMode.NoFma.In
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Hypot.F64.IN.Wide

open Mathri.IR Mathri.Hypot Mathri.Hypot.F64.Wide Mathri.F64 FloatLib.Floats
open Mathri.Rsqrt.F64 (fRange)
open Mathri.Hypot.F64.AnyMode (anHi anLo anKi)

set_option maxRecDepth 8000
set_option exponentiation.threshold 2000

/-! ## The programs -/

/-- The program with a table. -/
def tabFn : Fn2DI := inFastFn false "mathri_hypot_in_tab"

/-- Its cold call. -/
def coldIR {Γ : List Ty} (g : Fn2DI) (x y : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["x", "y"]) "hypot_in_tab" .cold g.body (.tcons x (.tcons y .tnil))

/-- The ends `nEnds` on `[B, A]`, for `tail` in `[hi, lo, w, d, y0, w', e, small, big, c, th, r, y2, x2, B, A]`. -/
def endsIR {Γ : List Ty} (tail : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .bool ::
      .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])) :
    Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "x2" (.mul64 (v# 1) (v# 1))
  (.let_ "y2" (.mul64 (v# 1) (v# 1))
  (.let_ "r" (.add64 (v# 1) (v# 0))
  (nLetsIR
    (.let_ "w" (.note (.rem "\nlo, hi = th + (d*y0 -+ w): they enclose h if they are neighbours.") <|
        nbrHalfIR wNbrH (v# 7))
    (.let_ "lo" (.add64 (v# 8) (.fma64 (v# 1) (v# 2) (.neg64 (v# 0))))
    (.let_ "hi" (.add64 (v# 9) (.fma64 (v# 2) (v# 3) (v# 1))) tail))))))

/-- `nbrOKS lo hi` on `[hi, lo]`. -/
def nbrIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .bool :=
  .eq (.or (.and (.iadd (.isub (.bits64 (v# 0)) (.bits64 (v# 1))) (.word 1#64)) (.word 0xfffffffffffffffd#64))
      (.shr (.xor (.bits64 (v# 1)) (.bits64 (v# 0))) 52)) (.word 0#64)

/-- The ends of the scaled `A`, `B`, in `[B, A, ki, k, l, h, c, wy, wx, y, x]`, scaled back. -/
def nearKer (g : Fn2DI) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: SCtx) (.tup [.f64, .f64]) :=
  endsIR (.ite (.expect (.ite
      (.ult (.isub (.bits64 (v# 11)) (.word 0x07b0000000000000#64)) (.word 0x76c0000000000000#64)) nbrIR (.bconst false)) true)
    (.tcons (.mul64 (v# 1) (v# 16)) (.tcons (.mul64 (v# 0) (v# 16)) .tnil))
    (coldIR g (v# 24) (v# 23)))

/-- The pairs that are not far apart. -/
def nearIR (g : Fn2DI) : Exp SCtx (.tup [.f64, .f64]) :=
  -- [l, h, c, wy, wx, y, x]
  .ite (.expect (.ult (.isub (v# 1) (.word 0x03d0000000000000#64)) (.word 0x7c00000000000000#64)) true)
    (.note (.rem "2^-962 <= h < 2^1022: the kernel of hypot_cr on both scaled by k, exactly.") <|
     .let_ "k" (scaleIR (v# 1) 0x6570000000000000 0x3ff0000000000000 0x1a70000000000000)
    (.let_ "ki" (scaleIR (v# 2) 0x1a70000000000000 0x3ff0000000000000 0x6570000000000000)
    (.let_ "A" (.mul64 (.ofBits64 (v# 3)) (v# 1))
    (.let_ "B" (.mul64 (.ofBits64 (v# 3)) (v# 2)) (nearKer g)))))
    (coldIR g (v# 6) (v# 5))

/-- `[h, h⁺]`, or `[h, h]` for `l = 0`. -/
def farEnds : Exp SCtx (.tup [.f64, .f64]) :=
  .tcons (.ofBits64 (v# 1)) (.tcons (.ofBits64 (.iadd (v# 1)
    (.shr (.iadd (v# 0) (.word 0x7fffffffffffffff#64)) 63))) .tnil)

/-- Every pair. -/
def wideIR (g : Fn2DI) : Exp [.f64, .f64] (.tup [.f64, .f64]) := farIR farEnds (nearIR g)

/-- The ends in the middle of the range. -/
def midIR (g : Fn2DI) : Exp KCtx (.tup [.f64, .f64]) :=
  .note (.rem "hypot with FMA: the kernel of hypot_cr.") <|
  .let_ "X" (v# 3) (.let_ "Y" (v# 3)
    (endsIR (.ite (.expect nbrIR true) (.tcons (v# 1) (.tcons (v# 0) .tnil)) (coldIR g (v# 19) (v# 18)))))

/-- `ker` on the near pairs in the middle of the range, else `rest`. -/
def nearGate {τ : Ty} (ker : Exp KCtx τ) (rest : Exp [.f64, .f64] τ) : Exp [.f64, .f64] τ :=
  .note (.rem "The exponents of x and y at most 27 apart, and away from the ends of the range.") <|
  .let_ "wx" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  (.let_ "wy" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ite
      (.ult (.iadd (.isub (v# 1) (v# 0)) (.word 0x01b0000000000000#64)) (.word 0x0360000000000000#64))
      (.ult (.isub (v# 1) (.word 0x26f0000000000000#64)) (.word 0x3630000000000000#64)) (.bconst false)) true)
    ker (rest.rename up2)))

/-- `ker` in the middle of the range, else `rest`, past the sorting. -/
def midGate {τ : Ty} (ker : Exp KCtx τ) (rest : Exp SCtx τ) : Exp SCtx τ :=
  .ite (.expect (.ult (.isub (v# 1) (.word 0x26f0000000000000#64)) (.word 0x3630000000000000#64)) true)
    (ker.rename up3) rest

/-- The SPMD program. -/
def vFn (g : Fn2DI) (name : String) : Fn2DI := ⟨name, nearGate (midIR g) (wideIR g)⟩

/-- `wideIR` as a function of its own. -/
def wideFn (g : Fn2DI) : Fn2DI := ⟨"mathri_hypot_in_wide", wideIR g⟩

/-- The scalar program. -/
def sFn (g : Fn2DI) (name : String) : Fn2DI :=
  ⟨name, farIR farEnds (midGate (midIR g) ((wideFn g).plain "hypot_in_wide" (v# 6) (v# 5)))⟩

/-! ## What they compute -/

local notation "pl" => (fun w => ExecFloat.Binary.ofNatBits w : Nat → Binary32)

/-- A pair as the value of a program. -/
abbrev tup (p : Binary64 × Binary64) : Binary64 × Binary64 × Unit := (p.1, p.2, ())

/-- The middle of the range. -/
def midF (g : Fn2DI) (x y : Binary64) : Binary64 × Binary64 :=
  if nbrOKS (nEnds x y).1 (nEnds x y).2 then nEnds x y else g.run x y

/-- The pairs that are not far apart. -/
noncomputable def nearF (g : Fn2DI) (x y : Binary64) : Binary64 × Binary64 :=
  if (anHi x y - 0x03d0000000000000#64).toNat < (0x7c00000000000000#64).toNat then
    if fRange (nR (sA x y) (sB x y)) ∧ nbrOKS (nEnds (sA x y) (sB x y)).1 (nEnds (sA x y) (sB x y)).2 then
      ((nEnds (sA x y) (sB x y)).1 * anKi (anHi x y), (nEnds (sA x y) (sB x y)).2 * anKi (anHi x y))
    else g.run x y
  else g.run x y

/-- Every pair. -/
noncomputable def wideF (g : Fn2DI) (x y : Binary64) : Binary64 × Binary64 :=
  if isFar (loW (wAbs x) (wAbs y)) (hiW (wAbs x) (wAbs y)) then
    (ExecFloat.Binary.ofNatBits (hiW (wAbs x) (wAbs y)).toNat,
      ExecFloat.Binary.ofNatBits (upW (loW (wAbs x) (wAbs y)) (hiW (wAbs x) (wAbs y))).toNat)
  else nearF g x y

private theorem tup_ite (c : Prop) [Decidable c] (a b : Binary64 × Binary64) :
    (if c then tup a else tup b) = tup (if c then a else b) := by split_ifs <;> rfl

theorem coldIR_eval {Γ : List Ty} (g : Fn2DI) (x y : Exp Γ .f64) (ρ : Env Γ) :
    (coldIR g x y).evalP pl ρ = tup (g.run (x.evalP pl ρ) (y.evalP pl ρ)) := by
  unfold coldIR
  simp only [Exp.evalP, Env.pushT]
  rfl

theorem midIR_eval (g : Fn2DI) (x y : Binary64) : (midIR g).evalP pl (kEnv x y) = tup (midF g x y) := by
  unfold midIR endsIR nLetsIR nbrIR midF
  simp only [Exp.evalP, Env.get, coldIR_eval]
  rw [← tup_ite]
  exact if_congr decide_eq_true_iff rfl rfl

private theorem nearKer_eval (g : Fn2DI) (A B ki k : Binary64) (l h wy wx : BitVec 64) (c : Bool) (y x : Binary64) :
    (nearKer g).evalP pl (.cons B (.cons A (.cons ki (.cons k (.cons l (.cons h (.cons c (.cons wy (.cons wx
      (.cons y (.cons x .nil))))))))))) =
      tup (if fRange (nR A B) ∧ nbrOKS (nEnds A B).1 (nEnds A B).2 then ((nEnds A B).1 * ki, (nEnds A B).2 * ki)
        else g.run x y) := by
  unfold nearKer endsIR nLetsIR nbrIR
  simp only [Exp.evalP, Env.get, coldIR_eval]
  rw [← tup_ite]
  exact if_congr (and_ite (fRange (nR A B)) (nbrOKS (nEnds A B).1 (nEnds A B).2)) rfl rfl

private theorem nearIR_eval (g : Fn2DI) (x y : Binary64) : (nearIR g).evalP pl (sEnv x y) = tup (nearF g x y) := by
  unfold nearIR sEnv
  simp only [Exp.evalP, Env.get, coldIR_eval, scaleIR_k, scaleIR_ki, nearKer_eval]
  unfold nearF
  by_cases h : (hiW (wAbs x) (wAbs y) - 0x03d0000000000000#64).toNat < (0x7c00000000000000#64).toNat
  · exact (ite_eq_left (decide_eq_true h)).trans (congrArg tup (ite_eq_left h).symm)
  · exact (ite_eq_right (by simpa using h)).trans (congrArg tup (ite_eq_right h).symm)

theorem wideIR_eval (g : Fn2DI) (x y : Binary64) :
    (wideIR g).evalP pl (.cons y (.cons x .nil)) = tup (wideF g x y) := by
  unfold wideIR wideF
  rw [farIR_eval, nearIR_eval, ← tup_ite]; rfl

/-! ## The promise -/

/-- The value of `g`, or an enclosure of the norm of finite `x`, `y`. -/
def OkI (g : Fn2DI) (x y : Binary64) (z : Binary64 × Binary64) : Prop :=
  z = g.run x y ∨ Fin64 x ∧ Fin64 y ∧ 0 < norm (val x) (val y) ∧ EnclX z.1 z.2 (norm (val x) (val y))

theorem in_of_ok {g : Fn2DI} (hg : HypotSpec64In g.run) {f : Binary64 → Binary64 → Binary64 × Binary64}
    (h : ∀ x y, OkI g x y (f x y)) : HypotSpec64In f := by
  obtain ⟨h0, a, b⟩ := hg
  have nan : ∀ {x : Binary64}, IsInf64 x → ¬ Fin64 x := by
    rintro x (h | h) <;> subst h <;> decide
  have ends : ∀ {s : Binary64 × Binary64 → Binary64}, HypotSpecEnds64 (fun x y => s (g.run x y)) →
      HypotSpecEnds64 (fun x y => s (f x y)) := by
    intro s ⟨a1, a2, a3⟩
    refine ⟨fun x y c => ?_, fun x y c c' => ?_, fun x y fx fy hx hy => ?_⟩
    · rcases h x y with e | ⟨fx, fy, -⟩
      · dsimp only; rw [e]; exact a1 x y c
      · exact (c.elim (fun c => nan c fx) fun c => nan c fy).elim
    · rcases h x y with e | ⟨fx, fy, -⟩
      · dsimp only; rw [e]; exact a2 x y c c'
      · exact (c.elim (fun c => F64.nan_not_fin c fx) fun c => F64.nan_not_fin c fy).elim
    · rcases h x y with e | ⟨-, -, p, -⟩
      · dsimp only; rw [e]; exact a3 x y fx fy hx hy
      · rw [hx, hy] at p
        simp [norm] at p
  refine ⟨fun x y fx fy => ?_, ends (s := Prod.fst) a, ends (s := Prod.snd) b⟩
  rcases h x y with e | ⟨-, -, -, e⟩
  · rw [e]; exact h0 x y fx fy
  · exact e

theorem midF_ok (g : Fn2DI) {x y : Binary64} (hx : (wAbs x).toNat < 1517 * 2 ^ 52) (hy : (wAbs y).toNat < 1517 * 2 ^ 52)
    (h : 623 * 2 ^ 52 ≤ (wAbs x).toNat ∨ 623 * 2 ^ 52 ≤ (wAbs y).toNat) : OkI g x y (midF g x y) := by
  obtain ⟨fx, fy, x1, y1, h⟩ := WideInst.mid_facts hx hy h
  unfold midF
  split_ifs with hn
  · refine .inr ⟨fx, fy, Real.sqrt_pos.2 ?_, nEnds_encl (n_range fx fy x1 y1 h) hn⟩
    have pos : ∀ {v : ℝ}, (2 : ℝ) ^ (-400 : ℤ) ≤ |v| → 0 < v ^ 2 := fun {v} h => by
      rw [← sq_abs]; exact pow_pos ((two_zpow_pos _).trans_le h) 2
    rcases h with h | h
    · exact add_pos_of_pos_of_nonneg (pos h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pos h)
  · exact .inl rfl

theorem wideF_ok (g : Fn2DI) (x y : Binary64) : OkI g x y (wideF g x y) := by
  unfold wideF
  split_ifs with hf
  · obtain ⟨fx, fy, X, -, -, -, X0, X1, -⟩ := far_spec hf
    exact .inr ⟨fx, fy, X0.trans_le X1, far_encl hf⟩
  unfold nearF
  split_ifs with h he
  · right
    obtain ⟨fx, fy, N0, N1, n, -, -, fki, vki, -, -, -, -, eN, s1, s2⟩ :=
      AnyMode.near_args .nearest x y h (not_far' h hf)
    change Real.sqrt (val (sA x y) ^ 2 + val (sB x y) ^ 2) = _ at eN
    have e := nEnds_encl he.1 he.2
    change EnclX _ _ (Real.sqrt (val (sA x y) ^ 2 + val (sB x y) ^ 2)) at e
    rw [eN] at e
    exact ⟨fx, fy, (two_zpow_pos _).trans_le N0,
      (AnyMode.NoFma.enclX_scale .nearest e fki vki N0 N1 s1 s2).2⟩
  · exact .inl rfl
  · exact .inl rfl

theorem nearGate_eval {τ : Ty} (ker : Exp KCtx τ) (rest : Exp [.f64, .f64] τ) (x y : Binary64) :
    (nearGate ker rest).evalP pl (.cons y (.cons x .nil)) =
      if (wAbs x - wAbs y + 0x01b0000000000000#64).toNat < (0x0360000000000000#64).toNat ∧
          (wAbs x - 0x26f0000000000000#64).toNat < (0x3630000000000000#64).toNat then ker.evalP pl (kEnv x y)
      else rest.evalP pl (.cons y (.cons x .nil)) := by
  unfold nearGate
  simp only [Exp.evalP, Env.get, and_ite]
  exact if_congr Iff.rfl rfl (Exp.rename_evalP pl rest up2 (.cons y (.cons x .nil)) (kEnv x y) fun _ => rfl)

theorem midGate_eval {τ : Ty} (ker : Exp KCtx τ) (rest : Exp SCtx τ) (x y : Binary64) :
    (midGate ker rest).evalP pl (sEnv x y) =
      if (hiW (wAbs x) (wAbs y) - 0x26f0000000000000#64).toNat < (0x3630000000000000#64).toNat then
        ker.evalP pl (kEnv x y)
      else rest.evalP pl (sEnv x y) :=
  if_congr (decide_eq_true_iff
      (p := (hiW (wAbs x) (wAbs y) - 0x26f0000000000000#64).toNat < (0x3630000000000000#64).toNat))
    (Exp.rename_evalP pl ker up3 (kEnv x y) (sEnv x y) fun _ => rfl) rfl

private theorem run_eq {f : Fn2DI} {x y : Binary64} {p : Binary64 × Binary64}
    (h : f.body.evalP pl (.cons y (.cons x .nil)) = tup p) : f.run x y = p := by
  unfold Fn2DI.run Exp.eval
  rw [h]

/-- The body of a call in the context past the sorting. -/
private theorem plain_eval (f : Fn2DI) (name : String) (x y : Binary64) :
    (f.plain name (v# 6) (v# 5) : Exp SCtx (.tup [.f64, .f64])).evalP pl (sEnv x y) =
      f.body.evalP pl (.cons y (.cons x .nil)) := by
  unfold Fn2DI.plain
  simp only [Exp.evalP, Env.pushT]
  rfl

theorem vFn_ok (g : Fn2DI) (name : String) (x y : Binary64) : OkI g x y ((vFn g name).run x y) := by
  have e := nearGate_eval (midIR g) (wideIR g) x y
  rw [midIR_eval, wideIR_eval, tup_ite] at e
  rw [run_eq (f := vFn g name) e]
  split_ifs with h
  · obtain ⟨a, b, c⟩ := WideInst.near_words h.1 h.2
    exact midF_ok g a b (.inl c)
  · exact wideF_ok g x y

theorem sFn_ok (g : Fn2DI) (name : String) (x y : Binary64) : OkI g x y ((sFn g name).run x y) := by
  have e := farIR_eval farEnds (midGate (midIR g) ((wideFn g).plain "hypot_in_wide" (v# 6) (v# 5))) x y
  have f := farIR_eval farEnds (nearIR g) x y
  have w := wideIR_eval g x y
  unfold wideIR at w
  rw [w] at f
  rw [midGate_eval, midIR_eval, plain_eval, show (wideFn g).body = wideIR g from rfl, wideIR_eval, tup_ite] at e
  by_cases hf : isFar (loW (wAbs x) (wAbs y)) (hiW (wAbs x) (wAbs y))
  · rw [ite_eq_left hf] at e f
    rw [run_eq (f := sFn g name) (e.trans f.symm)]
    exact wideF_ok g x y
  · rw [ite_eq_right hf] at e
    rw [run_eq (f := sFn g name) e]
    split_ifs with h
    · obtain ⟨a, b, c⟩ := WideInst.hi_words h
      exact midF_ok g a b c
    · exact wideF_ok g x y

/-! ## The certified programs -/

def scalar : CertifiedHypotIn := ⟨sFn tabFn "mathri_hypot_in", "Mathri.Hypot.F64.IN.Wide.scalar",
  in_of_ok (inFastFn_spec false _) (sFn_ok tabFn _)⟩

def spmd : CertifiedHypotIn := ⟨vFn tabFn "mathri_hypot_in", "Mathri.Hypot.F64.IN.Wide.spmd",
  in_of_ok (inFastFn_spec false _) (vFn_ok tabFn _)⟩

end Mathri.Hypot.F64.IN.Wide
