/-
The parts of `√(u + iv)` in binary64, for `v ≥ 0`, as the complex square roots and the inverse sine
family compute them: `t = √((hypot(u, v) + |u|)/2)` and `v/(2t)`, exchanged for `u < 0`. Both are
nonnegative with a clear sign bit.
-/
module

public import Mathri.Complex.Sqrt.Near
public import Mathri.Complex.Word
public import Mathri.F32.EFT
import Mathri.F32.Class
import Mathri.F64.Exact
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.SignBit

@[expose] public section

namespace Mathri.Complex

open FloatLib.Floats Mathri.IR
open Mathri.F64 (Fin64 val zero64)

/-- The value of a binary64 whose sign bit is clear. -/
def Pz (w : Binary64) : Prop := ExecFloat.Binary.toNatBits w < 2 ^ 63

/-- `|a|`: the word with its sign bit cleared. -/
def abs64E {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f64 := .ofBits64 (mag64 a)

/-- The meaning of `abs64E`. -/
def abs64F (x : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat

theorem abs64F_eq (x : Binary64) : abs64F x = ExecFloat.Binary.abs x := by
  rw [F64.abs_eq_word, abs64F, F64.toNat_and_mag64, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (F64.toNatBits_lt64 x)]

theorem abs64F_pz (x : Binary64) : Pz (abs64F x) := by
  unfold Pz; rw [abs64F_eq, F64.toNatBits_abs64]; exact Nat.mod_lt _ (by norm_num)

theorem abs64F_spec {x : Binary64} (hx : Fin64 x) : Fin64 (abs64F x) ∧ val (abs64F x) = |val x| := by
  rw [abs64F_eq]; exact ⟨F64.abs_fin hx, F64.val_abs hx⟩

theorem Pz.zero {w : Binary64} (h : Pz w) (hf : Fin64 w) (h0 : val w = 0) : w = zero64 := by
  have h1 := F64.word_zero hf h0
  have h2 : ExecFloat.Binary.toNatBits w < 2 ^ 63 := h
  rw [← ExecFloat.Binary.ofNatBits_toNatBits w, show ExecFloat.Binary.toNatBits w = 0 by omega]
  rfl

theorem Nr.absF {n b : ℕ} {w : Binary64} {r : ℝ} (h : Nr n b w r) (hn : n ≤ 1000) :
    Nr n b (abs64F w) r := by
  obtain ⟨h1, h2⟩ := abs64F_spec h.rel.1
  exact ⟨⟨h1, by rw [h2, abs_of_nonneg (h.val_nn hn)]; exact h.rel.2⟩, h.nn, h.rg⟩

/-- `|w|` for a value of either sign. -/
theorem Rel.absF {n b : ℕ} {w : Binary64} {r : ℝ} (h : Rel w r (n * U)) (hg : Rg b r) :
    Nr n b (abs64F w) |r| := by
  obtain ⟨h1, h2⟩ := abs64F_spec h.1
  refine ⟨⟨h1, ?_⟩, abs_nonneg _, hg.abs⟩
  rw [h2, abs_abs]; exact (abs_abs_sub_abs_le _ _).trans h.2

/-- `√(u + iv)` for `v ≥ 0` (`u` is `v# 1`, `v` is `v# 0`): the parts, as the function the programs
call. -/
def partsBody (h : Fn2D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "t = sqrt((hypot(u, v) + |u|) / 2): a sum of nonnegative terms, nothing cancels") <|
  .let_ "t" (abs64E (.sqrt64 (.mul64 (.add64 (call2 h (v# 1) (v# 0)) (abs64E (v# 1)))
    (.f64 0x3fe0000000000000))))
  (.note (.rem "o = v / (2t), the other part; the divisor is 1 for t = 0, where v = 0") <|
  .let_ "o" (abs64E (.div64 (v# 1)
      (.ite (.lt64 (.f64 0) (v# 0)) (.add64 (v# 0) (v# 0)) (.f64 0x3ff0000000000000))))
  (.note (.rem "u < 0 exchanges the real and imaginary parts") <|
  pairE (.ite (.lt64 (v# 3) (.f64 0)) (v# 0) (v# 1))
    (.ite (.lt64 (v# 3) (.f64 0)) (v# 1) (v# 0))))

/-- The call of `partsBody`. -/
def partsE {Γ : List Ty} (h : Fn2D) (u v : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["u", "v"]) "mathri_csqrt_parts" .dontCare (partsBody h)
    (.tcons u (.tcons v .tnil))

def partT (h : Fn2D) (u v : Binary64) : Binary64 :=
  abs64F (ExecFloat.Binary.sqrt ((h.run u v + abs64F u) * ExecFloat.Binary.ofNatBits 0x3fe0000000000000))

def partO (h : Fn2D) (u v : Binary64) : Binary64 :=
  abs64F (v / (if decide (zero64 < partT h u v) then partT h u v + partT h u v
    else ExecFloat.Binary.ofNatBits 0x3ff0000000000000))

def partRe (h : Fn2D) (u v : Binary64) : Binary64 :=
  if decide (u < zero64) then partO h u v else partT h u v
def partIm (h : Fn2D) (u v : Binary64) : Binary64 :=
  if decide (u < zero64) then partT h u v else partO h u v

theorem partsE_eval {Γ : List Ty} (h : Fn2D) (u v : Exp Γ .f64) (ρ : Env Γ) :
    (partsE h u v).eval ρ = (partRe h (u.eval ρ) (v.eval ρ), partIm h (u.eval ρ) (v.eval ρ), ()) :=
  rfl

/-- Binding a pair. -/
theorem unpack2 {ns : List String} {Γ : List Ty} {t : Ty} {s : Ty} (e : Exp Γ (.tup [s, s]))
    (body : Exp (s :: s :: Γ) t) (ρ : Env Γ) {a b : s.denote} (h : e.eval ρ = (a, b, ())) :
    (Exp.unpack (ts := [s, s]) e body ns).eval ρ = body.eval (.cons b (.cons a ρ)) := by
  change body.eval (Env.pushT (ts := [s, s]) (e.eval ρ) ρ) = _
  rw [h]; rfl

variable {h : Fn2D} {n b : ℕ} {u v : Binary64} {x y : ℝ}

theorem partT_near (hh : Hypot.HypotSpec64CR h.run) (hu : Rel u x (n * U)) (gu : Rg b x)
    (hv : Nr n b v |y|) (hn : n + 4 ≤ 1000) (hb : b + 3 ≤ 1000) :
    Nr (n + 4) (b + 3) (partT h u v) (sqBig x y) := by
  have h1 := hypot_near hh hu hv.rel gu hv.rg (by omega) (by omega)
  rw [norm_abs] at h1
  have h2 := h1.add ((hu.absF gu).mono (Nat.le_succ n) (Nat.le_succ b)) (by omega) (by omega)
  have h3 := (h2.mul half_spec (by omega) (by omega)).sqrt (by omega) (by omega)
  have e : sqBig x y = √((Hypot.norm x y + |x|) * (1 / 2)) := by
    unfold sqBig; rw [mul_one_div]
  rw [e]
  exact h3.absF (by omega)

theorem partO_near (hh : Hypot.HypotSpec64CR h.run) (hu : Rel u x (n * U)) (gu : Rg b x)
    (hv : Nr n b v |y|) (hn : n + n + 6 ≤ 1000) (hb : b + b + 4 ≤ 1000) :
    Nr (n + n + 6) (b + b + 4) (partO h u v) (sqOth x y) := by
  have ht := partT_near hh hu gu hv (by omega) (by omega)
  have h0 := F64.zero64_spec
  unfold partO
  refine Nr.absF ?_ hn
  by_cases hp : zero64 < partT h u v
  · rw [ite_eq_left (decide_eq_true hp)]
    have hp' : 0 < sqBig x y := by
      rwa [F64.lt_iff h0.1 ht.rel.1, h0.2, ht.pos_iff (by omega)] at hp
    exact (hv.div (ht.add ht (by omega) (by omega)) (by positivity) (by omega)
      (by omega)).mono (by omega) (by omega)
  · rw [ite_eq_right (by simpa using hp)]
    have hz : sqBig x y = 0 := by
      by_contra hc
      refine hp ?_
      rw [F64.lt_iff h0.1 ht.rel.1, h0.2, ht.pos_iff (by omega)]
      exact lt_of_le_of_ne (sqBig_nonneg _ _) (Ne.symm hc)
    have hy := (sqBig_eq_zero hz).2
    have h1 := F64.wOne64_spec
    have hv0 := hv.zero (by rw [hy, abs_zero])
    have hd := F64.div_ok hv.rel.1 h1.1 (by rw [h1.2]; norm_num) (by rw [hv0, h1.2]; norm_num)
    rw [hv0, zero_div, F64.roundAt_of_onGrid F64.onGrid_zero] at hd
    have hs : sqOth x y = 0 := by unfold sqOth; rw [hy, abs_zero, zero_div]
    rw [hs]
    refine ⟨⟨hd.1, ?_⟩, le_rfl, .inl rfl⟩
    have e : val (v / ExecFloat.Binary.ofNatBits 0x3ff0000000000000) = 0 := hd.2
    rw [abs_zero, mul_zero, sub_zero]
    exact (abs_eq_zero.2 e).le

theorem partT_pz : Pz (partT h u v) := abs64F_pz _
theorem partO_pz : Pz (partO h u v) := abs64F_pz _

theorem partRe_pz : Pz (partRe h u v) := by unfold partRe; split_ifs; exacts [partO_pz, partT_pz]
theorem partIm_pz : Pz (partIm h u v) := by unfold partIm; split_ifs; exacts [partT_pz, partO_pz]

theorem neg_test (hu : Rel u x (n * U)) (hn : n ≤ 1000) : u < zero64 ↔ x < 0 := by
  rw [F64.lt_iff hu.1 F64.zero64_spec.1, F64.zero64_spec.2]
  exact (rel_pos hu ((nU_le hn).2.trans_lt (by norm_num))).2

theorem partRe_near (hh : Hypot.HypotSpec64CR h.run) (hu : Rel u x (n * U)) (gu : Rg b x)
    (hv : Nr n b v |y|) (hn : n + n + 6 ≤ 1000) (hb : b + b + 4 ≤ 1000) :
    Nr (n + n + 6) (b + b + 4) (partRe h u v) (sqRe x y) := by
  have ht := partT_near hh hu gu hv (by omega) (by omega)
  have ho := partO_near hh hu gu hv hn hb
  have hc := neg_test hu (by omega)
  unfold partRe sqRe
  by_cases hx : x < 0
  · rw [ite_eq_left (decide_eq_true (hc.2 hx)), ite_eq_left hx]; exact ho
  · rw [ite_eq_right (by simpa using fun h' => hx (hc.1 h')), ite_eq_right hx]
    exact ht.mono (by omega) (by omega)

theorem partIm_near (hh : Hypot.HypotSpec64CR h.run) (hu : Rel u x (n * U)) (gu : Rg b x)
    (hv : Nr n b v |y|) (hn : n + n + 6 ≤ 1000) (hb : b + b + 4 ≤ 1000) :
    Nr (n + n + 6) (b + b + 4) (partIm h u v) (sqIm x y) := by
  have ht := partT_near hh hu gu hv (by omega) (by omega)
  have ho := partO_near hh hu gu hv hn hb
  have hc := neg_test hu (by omega)
  unfold partIm sqIm
  by_cases hx : x < 0
  · rw [ite_eq_left (decide_eq_true (hc.2 hx)), ite_eq_left hx]
    exact ht.mono (by omega) (by omega)
  · rw [ite_eq_right (by simpa using fun h' => hx (hc.1 h')), ite_eq_right hx]; exact ho

/-! ## The arguments: binary32 in binary64 -/

/-- A finite binary32 is `0` or between `2^-149` and `2^128`; so is a sum of two, whose grid is
that of the subnormals. -/
theorem rg32_add {a b : Binary32} (ha : F32.Fin32 a) (hb : F32.Fin32 b) :
    Rg 149 (F32.val a + F32.val b) := by
  have g : ∀ {c : Binary32}, F32.Fin32 c → ∃ k : ℤ, F32.val c = k * 2 ^ (-149 : ℤ) := fun {c} hc => by
    obtain ⟨m, e, h, -, he⟩ := F32.onGrid_val hc
    refine ⟨m * 2 ^ (e + 149).toNat, ?_⟩
    rw [h]; push_cast
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 2; omega
  have m : ∀ {c : Binary32}, F32.Fin32 c → |F32.val c| ≤ 2 ^ 128 := fun {c} hc => by
    have h : |F32.val c| ≤ 16777215 * 2 ^ (104 : ℤ) :=
      (Formats.BinaryInterchange.Model.abs_toReal_le_posMaxFinite_of_isFinite
        (ExecFloat.Binary.toModel c) hc).trans_eq F32.posMax_eq
    refine h.trans ?_
    norm_num
  obtain ⟨j, hj⟩ := g ha
  obtain ⟨k, hk⟩ := g hb
  have hu : |F32.val a + F32.val b| ≤ 2 ^ 149 := by
    refine (abs_add_le _ _).trans ((add_le_add (m ha) (m hb)).trans ?_)
    norm_num
  by_cases h0 : j + k = 0
  · left; rw [hj, hk, ← add_mul, ← Int.cast_add, h0]; simp
  · right
    refine ⟨?_, hu⟩
    rw [hj, hk, ← add_mul, ← Int.cast_add, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-149 : ℤ))]
    have : (1 : ℝ) ≤ |((j + k : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
    rw [show (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
    exact le_mul_of_one_le_left (by positivity) this

theorem rg32 {a : Binary32} (ha : F32.Fin32 a) : Rg 149 (F32.val a) := by
  have h0 : F32.Fin32 F32.zero32 ∧ F32.val F32.zero32 = 0 := by
    refine ⟨by decide, ?_⟩
    exact (F32.zero_of_magword (x := F32.zero32) (by decide)).2
  have := rg32_add ha h0.1
  rwa [h0.2, add_zero] at this

theorem ext_abs {a : Binary32} (ha : F32.Fin32 a) :
    Nr 0 149 (abs64F (F64.extF a)) |F32.val a| := by
  obtain ⟨h1, h2⟩ := F64.ext_spec ha
  obtain ⟨h3, h4⟩ := abs64F_spec h1
  refine ⟨⟨h3, by rw [h4, h2]; simp⟩, abs_nonneg _, (rg32 ha).abs⟩

end Mathri.Complex
