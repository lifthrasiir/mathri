/-
The binary32 `jv` and `yv` (`jvFn`, `yvFn`) keep their promises for every `v` with `|v| ≤ 2^24` and every `x`, with FMA and without: `jv_strong`, `yv_strong`
within `ulp f + 2^-24·|x·∂f/∂x|`; the special values are `jv_ends`, `yv_ends`.
-/
module

public import Mathri.Special.BesselJV.F32.Ends
public import Mathri.Sin.F32.PH
import Mathri.F32.Neg
import Mathri.Special.BesselJV.F32.Core
import Mathri.Special.BesselV.F32.Sn
import Mathri.Special.BesselV.F32.Bd
import Mathri.Pow.F32.ClampFns
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Special.BesselJV.F32

open Mathri.F64 Mathri.Special.BesselV Mathri.Special.BesselJ Mathri.Special.BesselN.F32 Mathri.Special.BesselV.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

variable {v x : Binary32}

/-- The words of `π` for the reduction. -/
abbrev hiW : List (BitVec 64) := Mathri.Sin.phHI Mathri.Real.piLo 129
abbrev midW : List (BitVec 64) := Mathri.Sin.phMID Mathri.Real.piLo 129

private theorem aj_of (hv : Ord32 v) (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) : Aj (aX v) (aX x) := by
  have A := ar_of hv.1 hx h0
  have g : ∀ {w : Binary32}, F32.Fin32 w → F32.OnGrid (val (aX w)) := fun {w} hw => by
    rw [(aX_ok hw).2]
    rcases abs_choice (F32.val w) with c | c <;> rw [c]
    · exact F32.onGrid_val hw
    · rw [← F32.val_neg hw]; exact F32.onGrid_val (F32.neg_fin hw)
  exact ⟨A.fa, A.fx, g hv.1, g hx, A.a0, by rw [(aX_ok hv.1).2]; exact hv.2, A.x0, A.x1⟩

private theorem hu_of (hv : Ord32 v) : Fin64 (extF v) ∧ ((wd v).toNat < 2 ^ 31 ∧ val (extF v) = val (aX v) ∨ 2 ^ 31 ≤ (wd v).toNat ∧ val (extF v) = -val (aX v)) := by
  obtain ⟨f, e⟩ := ext_spec hv.1
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign v hv.1
  have e : val (extF v) = F32.val v := e
  refine ⟨f, ?_⟩
  rw [e, (aX_ok hv.1).2, wd_nat]
  rcases lt_or_ge (ExecFloat.Binary.toNatBits v) (2 ^ 31) with c | c
  · exact .inl ⟨c, (abs_of_nonneg (s1 c)).symm⟩
  · exact .inr ⟨c, by rw [abs_of_nonpos (s2 c), neg_neg]⟩

/-- The main path, `x ≠ 0`. -/
private theorem core (fma y : Bool) (hv : Ord32 v) (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    let w := jyV fma hiW midW y (wd v) (wd x) (extF v) (aX v) (aX x)
    Fin64 w ∧ F32.CondClose (rndF w) (fV y (F32.val v) (|F32.val x|)) (abs ((|F32.val x|) * deriv (fV y (F32.val v)) (|F32.val x|))) 0 := by
  obtain ⟨f, h⟩ := hu_of hv
  have q := jy_ok fma y (aj_of hv hx h0) f h hx (aX_ok hx).2.symm rfl
  have e : val (extF v) = F32.val v := (ext_spec hv.1).2
  rwa [e, (aX_ok hx).2] at q

private theorem abs_pos32 (h : ExecFloat.Binary.toNatBits x < 2 ^ 31) : ExecFloat.Binary.abs x = x := by
  rw [← ExecFloat.Binary.ofNatBits_toNatBits (ExecFloat.Binary.abs x), F32.toNatBits_abs32, Nat.mod_eq_of_lt h, ExecFloat.Binary.ofNatBits_toNatBits]

private theorem hotx (hv : Ord32 v) (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) : HotJ ((wd x &&& 0x7fffffff#32) - 1#32) (wd v &&& 0x7fffffff#32) := by
  refine (hot_iff _ _ (by rw [wa_nat]; omega)).2 ?_
  rw [wa_nat, wa_nat]
  exact ⟨F32.word_nonzero hx h0, F32.word_fin hx, ord_iff.1 hv⟩

/-- **`J_v`.** -/
theorem jv_strong (fma : Bool) : JvStrong32 (jvF fma hiW midW) 0 := by
  intro v x hv hx hd
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
  have h0 : F32.val x ≠ 0 := by rcases hd with h | h; exacts [h.ne', h.1.ne]
  obtain ⟨fw, q⟩ := core fma false hv hx h0
  rw [show fV false (F32.val v) = jV (F32.val v) from rfl] at q
  rw [jvF_eq, ite_eq_left (hotx hv hx h0), wd_nat, show (0x80000000#32).toNat = 2 ^ 31 from rfl, sensX]
  rcases hd with h | ⟨h, hi⟩
  · rw [ite_eq_left (by by_contra c; linarith only [s2 (not_lt.1 c), h])]
    rwa [abs_of_pos h] at q
  · rw [ite_eq_right (fun c => by linarith only [s1 c, h]), ite_eq_left ((int_j hv).1.2 hi)]
    obtain ⟨n, hn⟩ := hi
    have p : ExecFloat.Binary.toNatBits (mgF (aX v)) % 2 = (n % 2).toNat := by
      rw [(int_j hv).2 |n| (by rw [hn, Int.cast_abs])]
      rcases abs_choice n with c | c <;> rw [c]
      congr 1; omega
    have x0 : 0 < -F32.val x := neg_pos.2 h
    rw [abs_of_neg h] at q
    -- the other side
    have ev : ∀ t : ℝ, jV (F32.val v) t = (-1) ^ n * jV (F32.val v) (-t) := fun t => by
      have := jV_neg_arg n (-t)
      rwa [neg_neg, ← hn] at this
    have dv : |F32.val x * deriv (jV (F32.val v)) (F32.val x)| = |-F32.val x * deriv (jV (F32.val v)) (-F32.val x)| := by
      have h0 := jV_has (F32.val v) x0
      have h1 : HasDerivAt (jV (F32.val v)) ((-1) ^ n * (jD (F32.val v) (-F32.val x) / -F32.val x * -1)) (F32.val x) := by
        have a := h0.comp (F32.val x) (hasDerivAt_neg (F32.val x))
        exact (a.const_mul ((-1) ^ n)).congr_of_eventuallyEq (.of_forall ev)
      rw [h1.deriv, h0.deriv, abs_mul, abs_mul, abs_mul, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, mul_one, abs_neg]
    rw [dv, ev (F32.val x), fl_eq, p]
    rcases Int.emod_two_eq_zero_or_one n with c | c
    · rw [c, Int.toNat_zero, ite_eq_left rfl, (Int.even_iff.2 c).neg_one_zpow, one_mul]; exact q
    · rw [c, ite_eq_right (by decide), (Int.odd_iff.2 c).neg_one_zpow, neg_one_mul, Mathri.F32.rndF_neg fw]
      exact cond_neg q

/-- **`Y_v`**, `x > 0`. -/
theorem yv_strong (fma : Bool) : YvStrong32 (yvF fma hiW midW) 0 := by
  intro v x hv hx h
  obtain ⟨-, s2, -, -⟩ := F32.val_word_sign x hx
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by by_contra c; linarith only [s2 (not_lt.1 c), h]
  have b := F32.word_nonzero hx h.ne'
  have a := F32.word_fin hx
  obtain ⟨-, q⟩ := core fma true hv hx h.ne'
  rw [show fV true (F32.val v) = yV (F32.val v) from rfl] at q
  rw [abs_of_pos h] at q
  rw [yvF_eq, ite_eq_left ((hot_iff _ _ (by rw [wd_nat]; omega)).2 (by
    rw [wd_nat, wa_nat]; exact ⟨by omega, by omega, ord_iff.1 hv⟩)), sensX]
  rwa [show aX x = extF x by rw [aX, abs_pos32 hs]] at q

theorem jvFn_strong (n : Nms) (fma : Bool) (name : String) : JvStrong32 (jvFn n fma hiW midW name).run 0 := by
  rw [show (jvFn n fma hiW midW name).run = jvF fma hiW midW from funext fun v => funext fun x => jvFn_run n fma _ _ name v x]; exact jv_strong fma

theorem yvFn_strong (n : Nms) (fma : Bool) (name : String) : YvStrong32 (yvFn n fma hiW midW name).run 0 := by
  rw [show (yvFn n fma hiW midW name).run = yvF fma hiW midW from funext fun v => funext fun x => yvFn_run n fma _ _ name v x]; exact yv_strong fma

theorem jvFn_spec (n : Nms) (fma : Bool) (name : String) : JvSpec32 (jvFn n fma hiW midW name).run 0 :=
  (jvFn_strong n fma name).spec (by
    rw [show (jvFn n fma hiW midW name).run = jvF fma hiW midW from funext fun v => funext fun x => jvFn_run n fma _ _ name v x]; exact jv_ends fma _ _)

theorem yvFn_spec (n : Nms) (fma : Bool) (name : String) : YvSpec32 (yvFn n fma hiW midW name).run 0 :=
  (yvFn_strong n fma name).spec (by
    rw [show (yvFn n fma hiW midW name).run = yvF fma hiW midW from funext fun v => funext fun x => yvFn_run n fma _ _ name v x]; exact yv_ends fma _ _)

end Mathri.Special.BesselJV.F32
