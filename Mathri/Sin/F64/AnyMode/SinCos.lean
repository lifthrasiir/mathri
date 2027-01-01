/-
The faithful binary64 `sincos` with FMA on every finite `x`, in the directed modes and in round-to-nearest: the reduction of
`Mathri.Sin.F64.AnyMode.Full` once, one row of the table and one pair of polynomials, then the sums of
`Mathri.Sin.F64.AnyMode.Head` twice,

    sin x = row(sh, sl, ch, cl),    cos x = row(ch, cl, -sh, -sl),

the second a quarter turn on. Each ends with `Mathri.F64.fixDD` in the directed modes (`fix`), with `h + l`
alone in round-to-nearest, where that is faithful: there it is the slow path of `mathri_sincos_p0`
(`Mathri.Sin.F64.P0.SinCosPair`).
-/
module

public import Mathri.Sin.F64.AnyMode.Full
public import Mathri.Sin.F64.P0.SinCosSpec
public import Mathri.Sin.F64.TableData
import Mathri.Sin.F64.AnyMode.FullSpec
import Mathri.Cos.F64.AnyMode.FullSpec
import Mathri.Cos.F64.Lower
import Mathri.Sin.F64.CR.Quick
import Mathri.Sin.F64.Fn
import Mathri.Sin.F64.Core
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The row a quarter turn on -/

/-- Every row `(a, b, c, d)` turned into `(c, d, -a, -b)`. -/
def ahTurn : List ℚ → List ℚ
  | a :: b :: c :: d :: t => c :: d :: -a :: -b :: ahTurn t
  | _ => []

/-- The row `j + 64` is `(ch, cl, -sh, -sl)` of the row `j`. -/
def ahTurnOK (qs : List ℚ) : Bool := decide (ahTurn qs = qs.drop 256 ++ qs.take 256)

set_option maxRecDepth 100000 in
theorem ahTurn_ok : ahTurnOK F64.TableData.T.qs = true := by decide +kernel

private theorem ahTurn_get : ∀ (j : ℕ) (l : List ℚ), 4 * j + 3 < l.length →
    (ahTurn l).getD (4 * j) 0 = l.getD (4 * j + 2) 0 ∧ (ahTurn l).getD (4 * j + 1) 0 = l.getD (4 * j + 3) 0 ∧
      (ahTurn l).getD (4 * j + 2) 0 = -l.getD (4 * j) 0 ∧ (ahTurn l).getD (4 * j + 3) 0 = -l.getD (4 * j + 1) 0
  | 0, a :: b :: c :: d :: t, _ => ⟨rfl, rfl, rfl, rfl⟩
  | j + 1, a :: b :: c :: d :: t, h => by
    have := ahTurn_get j t (by simp only [List.length_cons] at h; omega)
    simpa only [ahTurn, show 4 * (j + 1) = 4 * j + 1 + 1 + 1 + 1 by ring, List.getD_cons_succ,
      show ∀ n, 4 * j + 1 + 1 + 1 + 1 + n = 4 * j + n + 1 + 1 + 1 + 1 by intro n; ring] using this
  | _, [], h => by simp at h
  | _, [_], h => by simp at h
  | _, [_, _], h => by simp at h
  | _, [_, _, _], h => by simp at h

private theorem turn_idx {qs : List ℚ} (hl : qs.length = 1024) {j k : ℕ} (hj : j < 256) (hk : k < 4) :
    (qs.drop 256 ++ qs.take 256).getD (4 * j + k) 0 = qs.getD (4 * ((j + 64) % 256) + k) 0 := by
  simp only [List.getD_eq_getElem?_getD]
  congr 1
  rcases lt_or_ge j 192 with h | h
  · rw [List.getElem?_append_left (by rw [List.length_drop]; omega), List.getElem?_drop]
    congr 1; omega
  · rw [List.getElem?_append_right (by rw [List.length_drop]; omega), List.length_drop,
      List.getElem?_take_of_lt (by omega)]
    congr 1; omega

/-- The first entry of the row `i mod 256`. -/
def ahWord0 (ws : List (BitVec 64)) (i : BitVec 32) : Binary64 :=
  ExecFloat.Binary.ofNatBits (ws.getD ((i <<< 2).toNat % ws.length) 0).toNat

private theorem ah_words {T : D1Tab} (hok : T.ok = true) (i : BitVec 32) :
    (Fin64 (ahWord0 T.ws i) ∧ val (ahWord0 T.ws i) = T.qs.getD (4 * (i.toNat % 256)) 0) ∧
    (Fin64 (ahWord T.ws i 1#32) ∧ val (ahWord T.ws i 1#32) = T.qs.getD (4 * (i.toNat % 256) + 1) 0) ∧
    (Fin64 (ahWord T.ws i 2#32) ∧ val (ahWord T.ws i 2#32) = T.qs.getD (4 * (i.toNat % 256) + 2) 0) ∧
    (Fin64 (ahWord T.ws i 3#32) ∧ val (ahWord T.ws i 3#32) = T.qs.getD (4 * (i.toNat % 256) + 3) 0) := by
  have hlen : T.ws.length = 1024 := by
    simp only [D1Tab.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
    exact hok.1
  have hj : i.toNat % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have e0 := d1_idx4 i 0 (by norm_num)
  have e1 := d1_idx4 i 1 (by norm_num)
  have e2 := d1_idx4 i 2 (by norm_num)
  have e3 := d1_idx4 i 3 (by norm_num)
  rw [BitVec.add_zero, add_zero] at e0
  unfold ahWord ahWord0
  rw [hlen, e0, e1, e2, e3]
  exact ⟨T.decodes_all hok (by omega), T.decodes_all hok (by omega), T.decodes_all hok (by omega),
    T.decodes_all hok (by omega)⟩

/-- **The row of the cosine.** -/
theorem ah_turn_row {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (ht : ahTurnOK T.qs = true) {i : BitVec 32}
    {K : ℤ} (hi : (i.toNat : ℤ) % 256 = K % 256) :
    AhRow (ahWord T.ws i 2#32) (ahWord T.ws i 3#32) (-ahWord0 T.ws i) (-ahWord T.ws i 1#32)
      (Real.sin ((K + 64 : ℤ) * Real.pi / 128)) (Real.cos ((K + 64 : ℤ) * Real.pi / 128)) := by
  have hj : i.toNat % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have hi' : (((i + 64#32).toNat : ℕ) : ℤ) % 256 = (K + 64) % 256 := by
    rw [BitVec.toNat_add, show (64#32).toNat = 64 from rfl]; omega
  have hm : (i + 64#32).toNat % 256 = (i.toNat % 256 + 64) % 256 := by
    rw [BitVec.toNat_add, show (64#32).toNat = 64 from rfl]; omega
  obtain ⟨⟨f0, v0⟩, ⟨f1, v1⟩, ⟨f2, v2⟩, ⟨f3, v3⟩⟩ := ah_words hok i
  obtain ⟨⟨-, w0⟩, ⟨-, w1⟩, ⟨-, w2⟩, ⟨-, w3⟩⟩ := ah_words hok (i + 64#32)
  have hlen : T.qs.length = 1024 := by
    simp only [D1Tab.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
    exact hok.2.1
  obtain ⟨h0, h1, h2, h3⟩ := ahTurn_get (i.toNat % 256) T.qs (by omega)
  rw [of_decide_eq_true ht] at h0 h1 h2 h3
  have t0 := turn_idx hlen hj (k := 0) (by norm_num)
  simp only [add_zero] at t0
  rw [t0] at h0
  rw [turn_idx hlen hj (by norm_num)] at h1 h2 h3
  rw [hm] at w0 w1 w2 w3
  rw [h0] at w0; rw [h1] at w1; rw [h2] at w2; rw [h3] at w3
  refine (ah_row hok hcr hi').congr f2 f3 (neg_fin f0) (neg_fin f1) ?_ ?_ ?_ ?_
  · exact v2.trans w0.symm
  · exact v3.trans w1.symm
  · rw [val_neg f0, v0]; refine Eq.trans ?_ w2.symm; push_cast; rfl
  · rw [val_neg f1, v1]; refine Eq.trans ?_ w3.symm; push_cast; rfl

/-! ## The Lean model -/

/-- `(h, l)` close to `cos x`. -/
noncomputable def ahCosHL (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  ahRow m (ahWord ws (ahRed m x).1 2#32) (ahWord ws (ahRed m x).1 3#32) (-ahWord0 ws (ahRed m x).1)
    (-ahWord ws (ahRed m x).1 1#32) (ahRed m x).2.1 (ahRed m x).2.2

/-- The function: `(x, 1)` below `2^-27`, NaN twice at the infinities and NaN. -/
noncomputable def ahSinCos (ws : List (BitVec 64)) (fix : Bool) (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  if alt64Cond wAnLo x then (x, ExecFloat.Binary.ofNatBits 0x3ff0000000000000)
  else if alt64Cond wAnInf x then
    (ahEnd fix m (ahHL ws m 0#32 x).1 (ahHL ws m 0#32 x).2, ahEnd fix m (ahCosHL ws m x).1 (ahCosHL ws m x).2)
  else (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat,
    ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat)

/-! ## The program -/

/-- Both sums, on `[rl, rh, i, …]`: `(h, l)` of the sine and of the cosine. -/
def ahSinCosKerIR {Γ : List Ty} (ws : List (BitVec 64)) :
    Exp (.f64 :: .f64 :: .u32 :: Γ) (.tup [.f64, .f64, .f64, .f64]) :=
  .note (.rem "In any rounding mode: hs + ls ~ sin(i*pi/128 + rh + rl) and hc + lc ~ cos of it, within 2^-60.\n\
      The table row i mod 256 holds sin and cos of i*pi/128 as sh + sl and ch + cl.") <|
    .let_ "j" (.shl (v# 2) 2)
  (.let_ "sh" (.ofBits64 (.table "" ws (v# 0)))
  (.let_ "sl" (.ofBits64 (.table "" ws (.iadd (v# 1) (.word (1#32)))))
  (.let_ "ch" (.ofBits64 (.table "" ws (.iadd (v# 2) (.word (2#32)))))
  (.let_ "cl" (.ofBits64 (.table "" ws (.iadd (v# 3) (.word (3#32)))))
  (.note (.rem "\nPolynomials of rh alone, rl counted once: v ~ sin rh - rh + rl and c ~ cos rh - 1.") <|
    .let_ "z" (.mul64 (v# 6) (v# 6))
  (.let_ "r3" (.mul64 (v# 7) (v# 0))
  (.let_ "z4" (.mul64 (v# 1) (v# 1))
  (.let_ "v" (maIR true (v# 1) (maIR true (v# 2) (maIR true (v# 2) (.f64 wS3) (.f64 wS2)) (.f64 wS1)) (v# 8))
  (.let_ "c" (.mul64 (v# 3) (maIR true (v# 1) (.f64 wqC6) (maIR true (v# 3) (.f64 wqC4) (.f64 wNH))))
  (.note (.rem "\nhs = sh + ch*rh, es its rounding error (rounded once more), qs that of ch*rh (exact).\n\
      ls collects all below hs: es, sl, cl*rh, sh*(cos rh - 1) and ch*(sin rh - rh + rl).") <|
    .let_ "ps" (.mul64 (v# 6) (v# 11))
  (.let_ "qs" (peIR true (v# 7) (v# 12) (v# 0))
  (.let_ "hs" (.add64 (v# 10) (v# 1))
  (.let_ "es" (.add64 (.sub64 (v# 11) (v# 0)) (v# 2))
  (.let_ "ls" (maIR true (v# 10) (v# 5) (maIR true (v# 12) (v# 4) (.add64 (.add64 (v# 0) (v# 11))
      (maIR true (v# 9) (v# 15) (v# 2)))))
  (.note (.rem "\nThe cosine: the same a quarter turn on, with (ch, cl) for (sh, sl) and -(sh, sl) for (ch, cl).") <|
    .let_ "nh" (.neg64 (v# 13))
  (.let_ "nl" (.neg64 (v# 13))
  (.let_ "pc" (.mul64 (v# 1) (v# 18))
  (.let_ "qc" (peIR true (v# 2) (v# 19) (v# 0))
  (.let_ "hc" (.add64 (v# 15) (v# 1))
  (.let_ "ec" (.add64 (.sub64 (v# 16) (v# 0)) (v# 2))
  (.let_ "lc" (maIR true (v# 5) (v# 12) (maIR true (v# 17) (v# 11) (.add64 (.add64 (v# 0) (v# 16))
      (maIR true (v# 4) (v# 22) (v# 2)))))
    (.tcons (v# 9) (.tcons (v# 7) (.tcons (v# 2) (.tcons (v# 0) .tnil)))))))))))))))))))))))))

theorem ahSinCosKerIR_evalM {Γ : List Ty} (ws : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32)
    (i : BitVec 32) (rh rl : Binary64) (ρ : Env Γ) :
    (ahSinCosKerIR ws).evalM m pool (.cons rl (.cons rh (.cons i ρ))) =
      ((ahKer ws m i rh rl).1, (ahKer ws m i rh rl).2,
        (ahRow m (ahWord ws i 2#32) (ahWord ws i 3#32) (-ahWord0 ws i) (-ahWord ws i 1#32) rh rl).1,
        (ahRow m (ahWord ws i 2#32) (ahWord ws i 3#32) (-ahWord0 ws i) (-ahWord ws i 1#32) rh rl).2, ()) := by
  simp only [ahSinCosKerIR, Exp.evalM, maIR_evalM, peIR_evalM, Env.get, ahKer, ahRow, ahWord, ahWord0, anSide,
    anPoly]

/-- The two results, on `[lc, hc, ls, hs, …]`. -/
def ahSinCosEndIR {Γ : List Ty} (fix : Bool) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  if fix then
    .note (.rem "y + 2*e with e the error of y = h + l: within an ulp of the result in every \
        rounding mode.") <|
     .let_ "s" (.add64 (v# 3) (v# 2))
    (.let_ "ds" (.add64 (.sub64 (v# 4) (v# 0)) (v# 3))
    (.let_ "t" (.add64 (v# 3) (v# 2))
    (.let_ "dt" (.add64 (.sub64 (v# 4) (v# 0)) (v# 3))
      (.tcons (.add64 (v# 3) (.add64 (v# 2) (v# 2)))
        (.tcons (.add64 (v# 1) (.add64 (v# 0) (v# 0))) .tnil)))))
  else .tcons (.add64 (v# 3) (v# 2)) (.tcons (.add64 (v# 1) (v# 0)) .tnil)

private theorem ahSinCosEndIR_evalM {Γ : List Ty} (fix : Bool) (m : Mode) (pool : Nat → Binary32)
    (hs ls hc lc : Binary64) (ρ : Env Γ) :
    (ahSinCosEndIR fix).evalM m pool (.cons lc (.cons hc (.cons ls (.cons hs ρ)))) =
      (ahEnd fix m hs ls, ahEnd fix m hc lc, ()) := by
  cases fix <;> rfl

/-- The body around `red` and `ker`, the programs of the reduction and of the two sums. -/
def ahSinCosBody (fix : Bool) (red : Exp [.u64, .u64, .f64] (.tup [.u32, .f64, .f64]))
    (ker : Exp [.f64, .f64, .u32] (.tup [.f64, .f64, .f64, .f64])) : Exp [.f64] (.tup [.f64, .f64]) :=
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.ite (.expect (.ult (v# 0) (.word wAnLo)) false)
      (.note (.rem "Below 2^-27, x and 1 or their neighbours.") <|
        if fix then .tcons (v# 2) (.tcons (.f64 0x3ff0000000000000) .tnil)
        else .flag .underflow (v# 2) (.tcons (v# 2) (.tcons (.f64 0x3ff0000000000000) .tnil)))
    (.ite (.expect (.ult (v# 0) (.word wAnInf)) true)
      (.unpack (ts := [.u32, .f64, .f64]) (names := ["i", "rh", "rl"])
        (.call (ps := [.f64, .u64, .u64]) (params := ["x", "ux", "ax"]) "trig64_any_red" .hot red
          (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
      (.unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["hs", "ls", "hc", "lc"])
        (.call (ps := [.u32, .f64, .f64]) (params := ["i", "rh", "rl"]) "sincos_any_head" .hot
          ker (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
        (ahSinCosEndIR fix)))
      nanEndsIR)))

private theorem ahSinCosBody_evalM (fix : Bool) {red : Exp [.u64, .u64, .f64] (.tup [.u32, .f64, .f64])}
    {ker : Exp [.f64, .f64, .u32] (.tup [.f64, .f64, .f64, .f64])} (m : Mode) (pool : Nat → Binary32)
    (x : Binary64) {i : BitVec 32} {rh rl hs ls hc lc : Binary64}
    (e1 : red.evalM m pool (env3 x) = (i, rh, rl, ()))
    (e2 : ker.evalM m pool (.cons rl (.cons rh (.cons i .nil))) = (hs, ls, hc, lc, ())) :
    (ahSinCosBody fix red ker).evalM m pool (.cons x .nil) =
      if alt64Cond wAnLo x then (x, ExecFloat.Binary.ofNatBits 0x3ff0000000000000, ())
      else if alt64Cond wAnInf x then (ahEnd fix m hs ls, ahEnd fix m hc lc, ())
      else (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat,
        ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat, ()) := by
  unfold env3 at e1
  unfold ahSinCosBody alt64Cond
  simp only [Exp.evalM, Env.get, Env.pushT, decide_eq_true_eq]
  split_ifs
  · rfl
  · rfl
  · erw [e1]
    simp only [List.reverseAux, Env.get]
    erw [e2]
    exact ahSinCosEndIR_evalM fix m pool hs ls hc lc _
  · rfl

/-- The program of `sincos`. -/
def ahSinCosFn (ws : List (BitVec 64)) (fix : Bool) (name : String) : Fn1DI :=
  ⟨name, ahSinCosBody fix ahRedIR (ahSinCosKerIR ws)⟩

theorem ahSinCosFn_runM (ws : List (BitVec 64)) (fix : Bool) (name : String) (m : Mode) (x : Binary64) :
    (ahSinCosFn ws fix name).runM m x = ahSinCos ws fix m x := by
  have h := ahSinCosBody_evalM fix m (fun w => ExecFloat.Binary.ofNatBits w) x (ahRedIR_evalM m x)
    (ahSinCosKerIR_evalM ws m _ (ahRed m x).1 (ahRed m x).2.1 (ahRed m x).2.2 .nil)
  have e : ahHL ws m 0#32 x = ahKer ws m (ahRed m x).1 (ahRed m x).2.1 (ahRed m x).2.2 := by
    unfold ahHL; rw [BitVec.add_zero]
  unfold Fn1DI.runM ahSinCosFn ahSinCos
  rw [e]
  dsimp only
  erw [h]
  split_ifs <;> rfl

/-! ## The promise -/

/-- What the kernel needs of the reduction, for a value `s = sin(k·π/128 + r)`, `k` the row. -/
private theorem ah_red {m : Mode} {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) (off : ℤ) {s : ℝ}
    (hs : s = Real.sin (val x + off * Real.pi / 128)) (hs1 : 1 / 2 ^ 61 ≤ |s|)
    (hs2 : |val x| < 2 ^ 29 → |val x| ≤ 2 ^ 84 * |s|) :
    ∃ (K : ℤ) (r : ℝ), ((ahRed m x).1.toNat : ℤ) % 256 = K % 256 ∧ Fin64 (ahRed m x).2.1 ∧
      Fin64 (ahRed m x).2.2 ∧ s = Real.sin ((K + off : ℤ) * Real.pi / 128 + r) ∧
      |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧ |val (ahRed m x).2.1| ≤ 1 / 80 ∧
      (val (ahRed m x).2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (ahRed m x).2.1|) ∧
      |val (ahRed m x).2.1 + val (ahRed m x).2.2 - r| ≤ 8 / 2 ^ 69 * |s| ∧
      |val (ahRed m x).2.2| ≤ 1 / 2 ^ 15 * |s| ∧
      |val (ahRed m x).2.2| ≤ 23 / 10 * (1 / 4503599627370496) * |r| + 1 / 2 ^ 74 := by
  have hs0 := abs_nonneg s
  obtain ⟨K, hidx, frh, frl, hr, hh, hrh0, hred, hL, hLr⟩ := ahRed_ok m hx hlo
  have hX : s = Real.sin ((K + off : ℤ) * Real.pi / 128 + (val x - K * Real.pi / 128)) := by
    rw [hs]; congr 1; push_cast; ring
  have hge := qk_sin_ge (K + off) hr
  rw [← hX] at hge
  refine ⟨K, _, hidx, frh, frl, hX, hr, hh, hrh0, ?_, ?_, hLr⟩
  · rcases hred with ⟨h, a⟩ | a
    · linarith only [a, hge, hs1, hs2 h, hs0]
    · linarith only [a, hge, hs1, hs0]
  · rcases hL with ⟨h, a⟩ | a
    · linarith only [a, hge, hs1, hs2 h, hs0]
    · linarith only [a, hge, hs1, hs0]

/-- **`h + l` of the cosine.** -/
theorem ahCosHL_near {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (ht : ahTurnOK T.qs = true) (m : Mode)
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    NearDD (ExecFloat.Binary.ofNatBits wAhE2) (ahCosHL T.ws m x).1 (ahCosHL T.ws m x).2
      (Real.cos (val x)) (408 / 2 ^ 69) (371 / 2 ^ 69) := by
  have hc : Real.cos (val x) = Real.sin (val x + (64 : ℤ) * Real.pi / 128) := by
    rw [show val x + (64 : ℤ) * Real.pi / 128 = val x + Real.pi / 2 by push_cast; ring,
      Real.sin_add_pi_div_two]
  have hs1 := Cos.d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
  obtain ⟨K, r, hidx, frh, frl, hX, hr, hh, hrh0, hred, hL, hLr⟩ := ah_red (m := m) hx hlo 64 hc hs1
    fun h => (Cos.cos_low_rel (onGrid_val hx) h).2
  obtain ⟨g1, g2, g3, g4⟩ := ahRow_near m (ah_turn_row hok hcr ht hidx) frh frl hX hr hh hrh0 hred
    (κ := 23 / 10) (by norm_num) (by norm_num) hL hLr (le_trans (by norm_num) hs1)
  have H := (Cos.ahCos_near hok hcr m hx hlo).1
  exact ⟨g1, g2, H.fE, H.hE, H.he1, H.hB0, H.hBe,
    g3.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)), g4, H.h1, H.h2⟩

/-- The end `h + l` is faithful in round-to-nearest. -/
private theorem nearest_end {E h l : Binary64} {v e B : ℝ} (H : NearDD E h l v e B) (hB : B ≤ 1 / 2 ^ 55) :
    Fin64 (ahEnd false .nearest h l) ∧ |val (ahEnd false .nearest h l) - v| ≤ ulp v := by
  have hv0 := abs_nonneg v
  have a := H.hv.trans (mul_le_mul_of_nonneg_right hB hv0)
  have b := abs_le_of_sub a
  have h2 := H.h2
  have big : 8 * (2 : ℝ) ^ (900 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨f, r⟩ := addM_spec .nearest H.fh H.fl (by
    generalize (2 : ℝ) ^ (900 : ℤ) = T at h2 big
    linarith only [b, h2, big, hv0])
  refine ⟨f, ?_⟩
  change |val (ExecFloat.Binary.add h l .nearest) - v| ≤ ulp v
  rw [r]
  refine faithful (a.trans ?_)
  have g := ulp_ge v
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at g
  linarith only [g, hv0]

/-- **`sincos`**, both faithful: in the directed modes with `fix`, in round-to-nearest without. -/
theorem ahSinCos_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (ht : ahTurnOK T.qs = true) {m : Mode}
    {fix : Bool} (hm : (m = .down ∨ m = .up ∨ m = .towardZero) ∧ fix = true ∨ m = .nearest ∧ fix = false) :
    SinCosSpec64 (ahSinCos T.ws fix m) 0 := by
  have last : ∀ {E h l : Binary64} {v e : ℝ}, NearDD E h l v e (371 / 2 ^ 69) →
      Fin64 (ahEnd fix m h l) ∧ |val (ahEnd fix m h l) - v| ≤ ulp v := by
    intro E h l v e H
    rcases hm with ⟨hd, rfl⟩ | ⟨rfl, rfl⟩
    · exact H.faithful (by norm_num) hd
    · exact nearest_end H (by norm_num)
  have nan : ∀ x : Binary64, ¬ Fin64 x → ahSinCos T.ws fix m x =
      (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat,
        ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat) := by
    intro x hx
    have h2 : ¬ alt64Cond wAnInf x := fun h => hx (anInf_cond h)
    have h1 : ¬ alt64Cond wAnLo x := fun h => h2 (lt_trans h (by decide))
    unfold ahSinCos
    rw [ite_eq_right h1, ite_eq_right h2]
  have inf : ∀ {x : Binary64}, Fin64 x → alt64Cond wAnInf x := by
    intro x hx
    have := (fin_iff_word64 x).1 hx
    unfold alt64Cond
    rw [word64_abs_toNat, show wAnInf.toNat = 2047 * 2 ^ 52 from rfl]
    have hw := toNatBits_lt64 x
    omega
  have low : ∀ {x : Binary64}, alt64Cond wAnLo x →
      ahSinCos T.ws fix m x = (x, ExecFloat.Binary.ofNatBits 0x3ff0000000000000) := by
    intro x h; unfold ahSinCos; rw [ite_eq_left h]
  have mid : ∀ {x : Binary64}, Fin64 x → ¬ alt64Cond wAnLo x → ahSinCos T.ws fix m x =
      (ahEnd fix m (ahHL T.ws m 0#32 x).1 (ahHL T.ws m 0#32 x).2,
        ahEnd fix m (ahCosHL T.ws m x).1 (ahCosHL T.ws m x).2) := by
    intro x hx h; unfold ahSinCos; rw [ite_eq_right h, ite_eq_left (inf hx)]
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
  · dsimp only
    rw [zpow_zero, one_mul]
    by_cases h : alt64Cond wAnLo x
    · rw [low h]; exact ⟨hx, sin_tiny_ulp ((anLo_cond hx).1 h)⟩
    · rw [mid hx h]
      exact last (ahSin_near hok hcr m hx ((anLo_cond hx).2 h)).1
  · dsimp only; rw [nan x hx]; decide +kernel
  · have h : alt64Cond wAnLo x := by
      by_contra h
      have := (anLo_cond hx).2 h
      rw [h0, abs_zero] at this; norm_num at this
    dsimp only; rw [low h]
  · dsimp only
    rw [zpow_zero, one_mul]
    by_cases h : alt64Cond wAnLo x
    · rw [low h]; exact Cos.cos_tiny_ulp ((anLo_cond hx).1 h)
    · rw [mid hx h]
      exact last (ahCosHL_near hok hcr ht m hx ((anLo_cond hx).2 h))
  · dsimp only; rw [nan x hx]; decide +kernel

end Mathri.Sin
