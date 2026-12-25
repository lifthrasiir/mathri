/-
The binary32 `atan2` (`atan2f`, and `atan2pif` with other tables) by one division and a table of 401
centres (docs/atan2f.md, "Rows"), in round-to-nearest. With `ay`, `ax` the words of `|y|`, `|x|`:

    lo, hi = the smaller and the larger of ay, ax          2^-126 ≤ lo, hi finite, hi - lo ≤ 25·2^23,
                                                           else the slow path
    c, t = the row (lo - hi + 25·2^23)/2^19 of the table   c near lo/hi, t = κ·arctan c
    C, g = the row of the signs of y, x and of |y| > |x|   the result is C + g·κ·arctan(a/b)
    h = fma(-c, b, a)/fma(c, a, b)                         arctan(a/b) = arctan c + arctan h
                                                           (without FMA, a - c·b and c·a + b)
    v = fma(g·h, p(h²), fma(g, t, C))                      p of degree 3
    rnd(v)                                                 or the slow path, if v is near a midpoint

The difference of the two words bounds `a/b` within a sixteenth of a binade or two, so the row needs
no quotient. The slow path is another program, called (`Mathri.IR.Fn2.cold`).
-/
module

public import Mathri.IR.Cold
public import Mathri.F64.Cvt
public import Mathri.F64.Ops
public import Mathri.F32.Word

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (ofW wordOf)

/-- The data: the rows `c, t`, the rows `C, g`, and the words of the coefficients of `p`. -/
structure Tab where
  T : List (BitVec 64)
  O : List (BitVec 64)
  k0 : Nat
  k1 : Nat
  k2 : Nat
  k3 : Nat

/-- The word `k` of row `i`. -/
def at2 (T : List (BitVec 64)) (i : BitVec 32) (k : Nat) : Binary64 :=
  f64w (T.getD ((i <<< 1) ||| BitVec.ofNat 32 k).toNat 0).toNat

/-- `a·b + c`, with FMA or in two roundings. -/
def ma (fm : Bool) (a b c : Binary64) : Binary64 := if fm then ExecFloat.Binary.fma a b c else a * b + c

/-- `p(s)`. -/
def polyF (K : Tab) (s : Binary64) (fm : Bool := true) : Binary64 :=
  ma fm (s * s) (ma fm s (f64w K.k3) (f64w K.k2)) (ma fm s (f64w K.k1) (f64w K.k0))

/-- The numerator of `h`, `a - c·b`. -/
def numF (fm : Bool) (a b c : Binary64) : Binary64 :=
  if fm then ExecFloat.Binary.fma (-c) b a else a - c * b

/-- `h`. -/
def quotF (a b c : Binary64) (fm : Bool := true) : Binary64 := numF fm a b c / ma fm c a b

/-- `v`. -/
def kerF (K : Tab) (a b c t C g : Binary64) (fm : Bool := true) : Binary64 :=
  let h := quotF a b c fm
  ma fm (g * h) (polyF K (h * h) fm) (ma fm g t C)

/-- The low 29 bits of the word of `v` are farther than 96 from `2^28`. -/
def gate (v : Binary64) : Prop :=
  (192#64).toNat < ((bits64 v + 0x10000060#64) &&& 0x1fffffff#64).toNat

instance (v : Binary64) : Decidable (gate v) := by unfold gate; infer_instance

/-- The row of the signs. -/
def octW (uy ux : BitVec 32) (inv : Bool) : BitVec 32 :=
  ((uy >>> 31) <<< 2) ||| (((ux >>> 31) <<< 1) ||| (if inv then 1#32 else 0#32))

/-- Whether a word leaves the range of the fast path: the sign bit is set. -/
def outW (lo hi : BitVec 32) : BitVec 32 :=
  ((lo - 0x00800000#32) ||| (0x7f7fffff#32 - hi)) ||| (0x0c800000#32 - (hi - lo))

/-- The model of `ir`. -/
def model (K : Tab) (slow : Binary32 → Binary32 → Binary32) (y x : Binary32) (fm : Bool := true) :
    Binary32 :=
  let uy := wordOf y
  let ux := wordOf x
  let ay := uy &&& 0x7fffffff#32
  let ax := ux &&& 0x7fffffff#32
  let inv := decide (ax.toNat < ay.toNat)
  let lo := if inv then ax else ay
  let hi := if inv then ay else ax
  if (outW lo hi).toNat < (0x80000000#32).toNat then
    let i := ((lo + 0x0c800000#32) - hi) >>> 19
    let j := octW uy ux inv
    let v := kerF K (ofW lo) (ofW hi) (at2 K.T i 0) (at2 K.T i 1) (at2 K.O j 0) (at2 K.O j 1) fm
    if gate v then rndF v else slow y x
  else slow y x

/-! ## The program -/

/-- `ma`. -/
def maIR (fm : Bool) {Γ : List Ty} (a b c : Exp Γ .f64) : Exp Γ .f64 :=
  if fm then .fma64 a b c else .add64 (.mul64 a b) c

/-- `quotF`, in a context `[g, C, t, c, b, a, …]`. -/
def quotIR (fm : Bool) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .div64 (if fm then .fma64 (.neg64 (v# 3)) (v# 4) (v# 5) else .sub64 (v# 5) (.mul64 (v# 3) (v# 4)))
    (maIR fm (v# 3) (v# 5) (v# 4))

/-- The kernel in a context `[g, C, t, c, b, a, …]`. -/
def kerIR (K : Tab) (fm : Bool) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  -- [h, g, C, t, c, b, a]
  .let_ "h" (.note (.rem "h = (a - c*b)/(a*c + b) for a <= b, the two magnitudes, c from the table:")
      (.note (.rem "arctan(a/b) = arctan c + arctan h.") (quotIR fm)))
  -- [s, h, g, C, t, c, b, a]
  (.let_ "s" (.note (.rem "Result: (C + g*t) + g*h*p(h^2), p of degree 3.") (.mul64 (v# 0) (v# 0)))
  (maIR fm (.mul64 (v# 2) (v# 1))
    (maIR fm (.mul64 (v# 0) (v# 0)) (maIR fm (v# 0) (.f64 K.k3) (.f64 K.k2))
      (maIR fm (v# 0) (.f64 K.k1) (.f64 K.k0)))
    (maIR fm (v# 2) (v# 4) (v# 3))))

/-- The fast path in a context `[j, i, hi, lo, …]`, `i` and `j` twice the rows; `slow` in the
context of its rare arm. -/
def fastIR (K : Tab) (fm : Bool) {Γ : List Ty} (slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
    .f64 :: .u32 :: .u32 :: .u32 :: .u32 :: Γ) .f32) : Exp (.u32 :: .u32 :: .u32 :: .u32 :: Γ) .f32 :=
  -- [a, j, i, hi, lo], [b, a, j, i], [c, b, a, j, i], [t, c, b, a, j, i], [C, t, c, b, a, j]
  .note (.rem "c, t: the row of the table by (a - b) of the words, c near a/b, t = arctan c") <|
  .note (.rem "(times kappa); C, g: the row of the signs of y, x and of |y| > |x|.") <|
  .let_ "a" (.ext (.ofBits (v# 3)))
  (.let_ "b" (.ext (.ofBits (v# 3)))
  (.let_ "c" (.ofBits64 (.table "" K.T (.or (v# 3) (.word 0#32))))
  (.let_ "t" (.ofBits64 (.table "" K.T (.or (v# 4) (.word 1#32))))
  (.let_ "C" (.ofBits64 (.table "" K.O (.or (v# 4) (.word 0#32))))
  (.let_ "g" (.ofBits64 (.table "" K.O (.or (v# 5) (.word 1#32))))
  -- [v, g, C, t, c, b, a, j, i, hi, lo]
  (.let_ "v" (kerIR K fm)
  (.note (.rem "\nRounding test: the 29 bits of v below the binary32 result are farther than 96") <|
   .note (.rem "ulps from the midpoint, else the slow path.") <|
  .ite (.expect (.ult (.word 192#64)
      (.and (.iadd (.bits64 (v# 0)) (.word 0x10000060#64)) (.word 0x1fffffff#64))) true)
    (.rnd (v# 0)) slow)))))))

/-- The program from `[hi, lo, inv]` on. -/
def bodyIR (K : Tab) (fm : Bool) (slow : ∀ {Γ : List Ty}, Exp Γ .f32 → Exp Γ .f32 → Exp Γ .f32) :
    Exp [.u32, .u32, .bool, .u32, .u32, .u32, .u32, .f32, .f32] .f32 :=
  .note (.rem "The fast path needs the smaller magnitude at least 2^-126, the larger finite,") <|
  .note (.rem "and their words no more than 25 binades apart; the test is the sign bit of an") <|
  .note (.rem "OR of differences.") <|
  .ite (.expect (.ult (.or (.or (.isub (v# 1) (.word 0x00800000#32))
        (.isub (.word 0x7f7fffff#32) (v# 0)))
        (.isub (.word 0x0c800000#32) (.isub (v# 0) (v# 1)))) (.word 0x80000000#32)) true)
    -- [i, hi, lo, inv, ax, ay, ux, uy, x, y], [j, i, hi, lo, …]
    (.note (.rem "i, j: twice the row of the two tables (two words a row).") <|
    .let_ "i" (.shl (.shr (.isub (.iadd (v# 1) (.word 0x0c800000#32)) (v# 0)) 19) 1)
    (.let_ "j" (.shl (.or (.shl (.shr (v# 7) 31) 2) (.or (.shl (.shr (v# 6) 31) 1)
        (.ite (v# 3) (.word 1#32) (.word 0#32)))) 1)
    (fastIR K fm (slow (v# 17) (v# 16)))))
    (slow (v# 8) (v# 7))

/-- The program in round-to-nearest, on `[x, y]`; `slow` is the slow path. -/
def ir (K : Tab) (slow : ∀ {Γ : List Ty}, Exp Γ .f32 → Exp Γ .f32 → Exp Γ .f32) (fm : Bool := true) :
    Exp [.f32, .f32] .f32 :=
  -- [uy, x, y], [ux, uy, x, y], [ay, ux, uy, x, y], [ax, ay, ux, uy, x, y]
  .note (.rem "atan2 by one division and a table of 401 centres, in round-to-nearest. uy, ux:") <|
  .note (.rem "the words of y, x; ay, ax: of |y|, |x|.") <|
  .let_ "uy" (.bits (v# 1))
  (.let_ "ux" (.bits (v# 1))
  (.let_ "ay" (.and (v# 1) (.word 0x7fffffff#32))
  (.let_ "ax" (.and (v# 1) (.word 0x7fffffff#32))
  -- [inv, ax, ay, ux, uy, x, y]
  (.note (.rem "lo, hi: the smaller and the larger of the two magnitudes.") <|
  .let_ "inv" (.ult (v# 0) (v# 1))
  -- [lo, inv, ax, ay, ux, uy, x, y]
  (.let_ "lo" (.ite (v# 0) (v# 1) (v# 2))
  -- [hi, lo, inv, ax, ay, ux, uy, x, y]
  (.let_ "hi" (.ite (v# 1) (v# 3) (v# 2)) (bodyIR K fm slow)))))))

theorem idx_lt {i : BitVec 32} {n k : Nat} (hi : i.toNat < 2 ^ n) (hn : n < 31) (hk : k < 2) :
    ((i <<< 1) ||| BitVec.ofNat 32 k).toNat < 2 ^ (n + 1) := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  have h31 : 2 ^ (n + 1) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine Nat.or_lt_two_pow ?_ ?_
  · rw [Nat.shiftLeft_eq]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by rw [pow_succ]; omega)
  · have : 2 ^ 1 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

theorem octW_lt (uy ux : BitVec 32) (inv : Bool) : (octW uy ux inv).toNat < 2 ^ 3 := by
  unfold octW
  rw [BitVec.toNat_or, BitVec.toNat_or]
  refine Nat.or_lt_two_pow ?_ (Nat.or_lt_two_pow ?_ ?_)
  · bv_omega
  · bv_omega
  · cases inv <;> decide

theorem table_eq {T : List (BitVec 64)} {n : Nat} (hT : T.length = 2 ^ (n + 1)) (hn : n < 31)
    {i : BitVec 32} (hi : i.toNat < 2 ^ n) {k : Nat} (hk : k < 2) :
    (ExecFloat.Binary.ofNatBits (T.getD (((i <<< 1) ||| BitVec.ofNat 32 k).toNat % T.length) 0).toNat :
      Binary64) = at2 T i k := by
  rw [hT, Nat.mod_eq_of_lt (idx_lt hi hn hk)]; rfl

private theorem kerIR_eval (K : Tab) (fm : Bool) (pool : Nat → Binary32) {Γ : List Ty}
    (a b c t C g : Binary64) (ρ : Env Γ) :
    (kerIR K fm).evalP pool (.cons g (.cons C (.cons t (.cons c (.cons b (.cons a ρ)))))) =
      kerF K a b c t C g fm := by cases fm <;> rfl

private theorem fastIR_eval {K : Tab} (fm : Bool) (hT : K.T.length = 2 ^ 10) (hO : K.O.length = 2 ^ 4)
    {Γ : List Ty} (slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
      .f64 :: .u32 :: .u32 :: .u32 :: .u32 :: Γ) .f32) {j i : BitVec 32} (hi : i.toNat < 2 ^ 9)
    (hj : j.toNat < 2 ^ 3) (h l : BitVec 32) (ρ : Env Γ) {r : Binary32}
    (hs : ∀ (a b c d e f g : Binary64) (u v w z : BitVec 32),
      slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons b (.cons c (.cons d (.cons e
        (.cons f (.cons g (.cons u (.cons v (.cons w (.cons z ρ))))))))))) = r) :
    (fastIR K fm slow).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (j <<< 1) (.cons (i <<< 1) (.cons h (.cons l ρ)))) =
      if gate (kerF K (ofW l) (ofW h) (at2 K.T i 0) (at2 K.T i 1) (at2 K.O j 0) (at2 K.O j 1) fm) then
        rndF (kerF K (ofW l) (ofW h) (at2 K.T i 0) (at2 K.T i 1) (at2 K.O j 0) (at2 K.O j 1) fm)
      else r := by
  have t0 := table_eq hT (by norm_num) hi (k := 0) (by norm_num)
  have t1 := table_eq hT (by norm_num) hi (k := 1) (by norm_num)
  have o0 := table_eq hO (by norm_num) hj (k := 0) (by norm_num)
  have o1 := table_eq hO (by norm_num) hj (k := 1) (by norm_num)
  simp only [fastIR, Exp.evalP, Env.get, kerIR_eval, hs]
  generalize at2 K.T i 0 = c at t0 ⊢
  generalize at2 K.T i 1 = t at t1 ⊢
  generalize at2 K.O j 0 = C at o0 ⊢
  generalize at2 K.O j 1 = g at o1 ⊢
  rw [t0, t1, o0, o1]
  change (if decide (gate (kerF K (ofW l) (ofW h) c t C g fm)) = true then _ else _) = _
  simp only [decide_eq_true_eq]
  rfl

/-- What the range test tells. -/
theorem outW_spec {lo hi : BitVec 32} (h1 : hi.toNat < 2 ^ 31)
    (h : (outW lo hi).toNat < (0x80000000#32).toNat) :
    0x00800000 ≤ lo.toNat ∧ hi.toNat < 0x7f800000 ∧ hi.toNat ≤ lo.toNat + 0x0c800000 := by
  unfold outW at h
  have key : ∀ a b : BitVec 32, (a ||| b).toNat < (0x80000000#32).toNat →
      a.toNat < 2 ^ 31 ∧ b.toNat < 2 ^ 31 := fun a b h => by
    rw [BitVec.toNat_or] at h
    exact ⟨lt_of_le_of_lt Nat.left_le_or h, lt_of_le_of_lt Nat.right_le_or h⟩
  obtain ⟨h2, h3⟩ := key _ _ h
  obtain ⟨h4, h5⟩ := key _ _ (show ((lo - 0x00800000#32) ||| (0x7f7fffff#32 - hi)).toNat < _ from h2)
  clear h h2 key
  refine ⟨?_, ?_, ?_⟩
  · clear h3 h5; bv_omega
  · clear h3 h4; bv_omega
  · clear h4 h5; bv_omega

/-- The model from `lo`, `hi` on. -/
def bodyF (K : Tab) (slow : Binary32 → Binary32 → Binary32) (y x : Binary32) (uy ux lo hi : BitVec 32)
    (inv : Bool) (fm : Bool := true) : Binary32 :=
  if (outW lo hi).toNat < (0x80000000#32).toNat then
    let i := ((lo + 0x0c800000#32) - hi) >>> 19
    let j := octW uy ux inv
    let v := kerF K (ofW lo) (ofW hi) (at2 K.T i 0) (at2 K.T i 1) (at2 K.O j 0) (at2 K.O j 1) fm
    if gate v then rndF v else slow y x
  else slow y x

private theorem bodyIR_eval {K : Tab} (fm : Bool) (hT : K.T.length = 2 ^ 10) (hO : K.O.length = 2 ^ 4)
    (slow : ∀ {Γ : List Ty}, Exp Γ .f32 → Exp Γ .f32 → Exp Γ .f32)
    (f : Binary32 → Binary32 → Binary32) (hs : ∀ {Γ : List Ty} (a b : Exp Γ .f32) (ρ : Env Γ),
      (slow a b).eval ρ = f (a.eval ρ) (b.eval ρ)) (y x : Binary32) (uy ux ay ax lo hi : BitVec 32)
    (inv : Bool) (h0 : lo.toNat ≤ hi.toNat) (h1 : hi.toNat < 2 ^ 31) :
    (bodyIR K fm slow).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons hi (.cons lo (.cons inv (.cons ax (.cons ay (.cons ux (.cons uy (.cons x
          (.cons y .nil))))))))) = bodyF K f y x uy ux lo hi inv fm := by
  unfold Exp.eval at hs
  let ρ' : Env [.bool, .u32, .u32, .u32, .u32, .f32, .f32] :=
    .cons inv (.cons ax (.cons ay (.cons ux (.cons uy (.cons x (.cons y .nil))))))
  have base : (bodyIR K fm slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons hi (.cons lo ρ')) =
      if (outW lo hi).toNat < (0x80000000#32).toNat then
        (fastIR K fm (slow (v# 17) (v# 16))).evalP (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons (octW uy ux inv <<< 1) (.cons ((((lo + 0x0c800000#32) - hi) >>> 19) <<< 1)
            (.cons hi (.cons lo ρ'))))
      else f y x := by
    simp only [bodyIR, Exp.evalP, Env.get, hs, decide_eq_true_eq, ρ']
    rfl
  refine base.trans ?_
  unfold bodyF
  by_cases h : (outW lo hi).toNat < (0x80000000#32).toNat
  · rw [ite_eq_left h, ite_eq_left h]
    have hi' : (((lo + 0x0c800000#32) - hi) >>> 19).toNat < 2 ^ 9 := by
      obtain ⟨h2, h3, h4⟩ := outW_spec h1 h
      clear h base; bv_omega
    exact fastIR_eval fm hT hO _ hi' (octW_lt uy ux inv) hi lo ρ'
      (fun _ _ _ _ _ _ _ _ _ _ _ => by rw [hs]; rfl)
  · rw [ite_eq_right h, ite_eq_right h]

theorem model_eq (K : Tab) (slow : Binary32 → Binary32 → Binary32) (y x : Binary32)
    (fm : Bool := true) : model K slow y x fm =
      let ay := wordOf y &&& 0x7fffffff#32
      let ax := wordOf x &&& 0x7fffffff#32
      let inv := decide (ax.toNat < ay.toNat)
      bodyF K slow y x (wordOf y) (wordOf x) (if inv then ax else ay) (if inv then ay else ax) inv fm := rfl

/-- **The program is the model.** -/
theorem ir_eval {K : Tab} (hT : K.T.length = 2 ^ 10) (hO : K.O.length = 2 ^ 4)
    (slow : ∀ {Γ : List Ty}, Exp Γ .f32 → Exp Γ .f32 → Exp Γ .f32)
    (f : Binary32 → Binary32 → Binary32) (hs : ∀ {Γ : List Ty} (a b : Exp Γ .f32) (ρ : Env Γ),
      (slow a b).eval ρ = f (a.eval ρ) (b.eval ρ)) (y x : Binary32) (fm : Bool := true) :
    (ir K slow fm).eval (.cons x (.cons y .nil)) = model K f y x fm := by
  rw [model_eq (fm := fm)]
  dsimp only
  have hlt : ∀ a : BitVec 32, (a &&& 0x7fffffff#32).toNat < 2 ^ 31 := fun a => by
    rw [BitVec.toNat_and]; exact lt_of_le_of_lt Nat.and_le_right (by decide)
  have h1 := hlt (wordOf x)
  have h2 := hlt (wordOf y)
  refine Eq.trans ?_ (bodyIR_eval fm hT hO slow f hs y x (wordOf y) (wordOf x) (wordOf y &&& 0x7fffffff#32)
    (wordOf x &&& 0x7fffffff#32) _ _ _ ?_ ?_)
  · rfl
  · split_ifs with h
    · exact (of_decide_eq_true h).le
    · exact not_lt.1 (by simpa using h)
  · split_ifs <;> assumption

/-- `ir` with a certified program behind a cold call as the slow path. -/
theorem ir_cold_run {K : Tab} (hT : K.T.length = 2 ^ 10) (hO : K.O.length = 2 ^ 4) (g : Fn2)
    (name cold : String) (fm : Bool := true) :
    (⟨name, ir K (g.cold cold) fm⟩ : Fn2).run = fun y x => model K g.run y x fm :=
  funext fun y => funext fun x => ir_eval hT hO _ g.run (fun a b ρ => g.cold_eval cold a b ρ) y x fm

end Mathri.Atan2.Row
