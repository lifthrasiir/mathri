/-
`mathri_digammaf_p0` by the fast kernel (`Mathri.Special.Digamma.F32.P0.Ker`): `fastFn` is within an ulp in round-to-nearest
(`fastFn_spec`), and with `anyFn` tried first outside it in every mode (`anyFn_spec`, `Mathri.TryModeN`). No axiom.
-/
module

public import Mathri.Special.Digamma.F32.P0.FastFn
public import Mathri.Special.Digamma.F64.P0A.Gen
import Mathri.Special.Digamma.F32.P0.KerSpec
import Mathri.Special.F32.RndClose26
import Mathri.Special.F32.AnyRnd
import Mathri.F32.Bits
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Digamma.F32.Fast

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Special.Digamma.F64 Mathri.Special.F32

set_option exponentiation.threshold 2000

/-! ## The last rounding -/

private theorem nrmB_eq {b : BitVec 64} (h1 : 897 * 2 ^ 52 ≤ b.toNat % 2 ^ 63) (h2 : b.toNat % 2 ^ 63 < 1087 * 2 ^ 52) :
    nrmB b = F32.rndWB b := by
  have hb := b.isLt
  have hA : (b &&& 0x7fffffffffffffff#64).toNat = b.toNat % 2 ^ 63 := by
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hE : ¬ ((b &&& 0x7fffffffffffffff#64) >>> 52).toNat < (897#64).toNat := by
    rw [BitVec.toNat_ushiftRight, hA, Nat.shiftRight_eq_div_pow, show (897#64).toNat = 897 from rfl]; omega
  have o1 : ∀ c : BitVec 64, ((c >>> 29) &&& 1#64).toNat = c.toNat / 2 ^ 29 % 2 := fun c => by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (1#64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have t1 : ((((b + ((b >>> 29) &&& 1#64)) + 0xc80000000fffffff#64) >>> 29).setWidth 32).toNat =
      (b.toNat % 2 ^ 63 + b.toNat % 2 ^ 63 / 2 ^ 29 % 2 + 0xfffffff - 896 * 2 ^ 52) / 2 ^ 29 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, BitVec.toNat_add, o1,
      show (0xc80000000fffffff#64).toNat = 0xc80000000fffffff from rfl]
    clear hE hA o1
    obtain ⟨s, hs⟩ : ∃ s, s = b.toNat / 2 ^ 63 := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A, A = b.toNat % 2 ^ 63 := ⟨_, rfl⟩
    have hsA : b.toNat = 2 ^ 63 * s + A := by omega
    have s1 : s ≤ 1 := by omega
    rw [← hA] at h1 h2 ⊢
    rw [hsA]
    have ho : (2 ^ 63 * s + A) / 2 ^ 29 % 2 = A / 2 ^ 29 % 2 := by omega
    rw [ho]
    have ho2 : A / 2 ^ 29 % 2 ≤ 1 := by omega
    generalize A / 2 ^ 29 % 2 = o at ho2 ⊢
    clear hsA hs hA ho hb
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 s1 with rfl | rfl <;> omega
  have t2 : ((b >>> 32).setWidth 32 &&& 0x80000000#32).toNat = 2 ^ 31 * (b.toNat / 2 ^ 63) := by
    have e : ((b >>> 32).setWidth 32 &&& 0x80000000#32) = ((b >>> 63).setWidth 32) <<< 31 := by
      ext i hi
      have hm : ∀ i : Fin 32, (0x80000000#32).getLsbD i = decide (i.val = 31) := by decide +kernel
      rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, hm ⟨i, hi⟩, BitVec.getLsbD_shiftLeft]
      by_cases h : i = 31
      · subst h; simp
      · simp [h, show i < 31 by omega]
    rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega
  apply BitVec.eq_of_toNat_eq
  unfold nrmB F32.rndWB
  dsimp only
  rw [ite_eq_right (by rwa [decide_eq_true_iff]), BitVec.toNat_or, t1, t2, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_sub, BitVec.toNat_add,
    BitVec.toNat_add, o1, hA, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    show (0xfffffff#64).toNat = 0xfffffff from rfl, show (0x3800000000000000#64).toNat = 896 * 2 ^ 52 from rfl]
  omega

private theorem nrm_close {y : Binary64} {v : ℝ} (fy : Fin64 y) (hw : 0x3f5fffffffffffff < ExecFloat.Binary.toNatBits y % 2 ^ 63)
    (hy : |val y| ≤ 2 ^ 60) (h : |val y - v| ≤ 1 / 2 ^ 26 * |v|) : Pow.Close32 (nrmF y) v 0 := by
  have hb := toNatBits_lt64 y
  have n : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)).toNat = ExecFloat.Binary.toNatBits y := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  have hu : ExecFloat.Binary.toNatBits y % 2 ^ 63 < 1087 * 2 ^ 52 := by
    by_contra c
    have := (le_abs_of_word fy (T := 1087) (by norm_num) (by omega)).1
    rw [show (((1087 : ℕ) : ℤ) - 1023) = ((64 : ℕ) : ℤ) by norm_num, zpow_natCast] at this
    linarith only [this, hy, show (2 : ℝ) ^ 60 < 2 ^ 64 by norm_num]
  have e : nrmF y = F32.rndWF y := by
    unfold nrmF F32.rndWF
    rw [nrmB_eq (by rw [n]; omega) (by rw [n]; exact hu)]
  have h1 := abs_sub_abs_le_abs_sub v (val y)
  rw [abs_sub_comm] at h1
  have v0 := abs_nonneg v
  have hv : |v| ≤ 2 ^ 126 := by
    norm_num at h hy ⊢; linarith only [h, h1, hy, v0]
  obtain ⟨f, k⟩ := rndW_faithful fy hv (h.trans (mul_le_mul_of_nonneg_right (by norm_num) v0))
  exact .inl ⟨e ▸ f, by rw [zpow_zero, one_mul, e]; exact k⟩

/-! ## The ends -/

private theorem out_nan {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    ¬ (0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000) := by
  have hn := F32.nan_ax hx
  rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
  omega

/-- A function that the kernel computes, `und` and `spe` being another one that keeps the promise, or right themselves. -/
private theorem spec_of {f g : Binary32 → Binary32} (hg : Spec32 g 0) (m : Mode) {last lastT : Binary64 → Binary32} {pol : Binary32}
    {und spe : Binary32 → Binary32}
    (h1 : ∀ {y : Binary64} {v : ℝ}, Fin64 y → 0x3f5fffffffffffff < ExecFloat.Binary.toNatBits y % 2 ^ 63 → |val y| ≤ 2 ^ 60 →
      |val y - v| ≤ 1 / 2 ^ 26 * |v| → Pow.Close32 (last y) v 0)
    (h2 : ∀ {y : Binary64} {v : ℝ}, Fin64 y → |val y - v| ≤ 1 / 2 ^ 26 * |v| → Pow.Close32 (lastT y) v 0)
    (hp : ExecFloat.Binary.isNaN pol = true)
    (s1 : spe F32.zero32 = F32.ninf32) (s2 : spe Mathri.Tgamma.nzero32 = F32.inf32) (s3 : spe F32.inf32 = F32.inf32)
    (s4 : ExecFloat.Binary.isNaN (spe F32.ninf32) = true) (s5 : ∀ x, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (spe x) = true)
    (hf : ∀ x, f x = kerM m last lastT (und x) pol (spe x) x ∨ f x = g x) (hu : ∀ x, kerM m last lastT (und x) pol (spe x) x = und x → f x = g x) :
    Spec32 f 0 := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hg
  have out : ∀ {x : Binary32}, ¬ (0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000) →
      f x = spe x ∨ f x = g x := fun {x} h => by
    have := hf x; rwa [kerM_spe m last lastT (und x) pol (spe x) h] at this
  refine ⟨fun x fx h0 hn => ?_, ?_, ?_, fun x fx h0 hn => ?_, ?_, ?_, fun x hx => ?_⟩
  · rcases hf x with e | e
    swap
    · rw [e]; exact g1 x fx h0 hn
    rcases kerM_fin m last lastT (und x) pol (spe x) fx h0 hn with k | ⟨y, fy, hy, k | ⟨w, b, k⟩⟩
    · rw [hu x k]; exact g1 x fx h0 hn
    · rw [e, k]; exact h2 fy hy
    · rw [e, k]; exact h1 fy w b hy
  · rcases out (x := F32.zero32) (by decide +kernel) with e | e <;> rw [e] <;> assumption
  · rcases out (x := Mathri.Tgamma.nzero32) (by decide +kernel) with e | e <;> rw [e] <;> assumption
  · rcases hf x with e | e <;> rw [e]
    · rw [kerM_pole m last lastT (und x) pol (spe x) fx h0 hn]; exact hp
    · exact g4 x fx h0 hn
  · rcases out (x := F32.inf32) (by decide +kernel) with e | e <;> rw [e] <;> assumption
  · rcases out (x := F32.ninf32) (by decide +kernel) with e | e <;> rw [e] <;> assumption
  · rcases out (out_nan hx) with e | e <;> rw [e]
    · exact s5 x hx
    · exact g7 x hx

/-- **In round-to-nearest.** -/
theorem fastFn_spec (b : Bool) {D : Tabs} (hD : TabsOK D) (name : String) : Spec32 (fastFn b D name).run 0 := by
  have hg := dgfFn_spec b hD ""
  have e : ∀ x, (fastFn b D name).run x = kerM .nearest rndF rndF ((dgfFn b D "").run x) (ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat)
      ((dgfFn b D "").run x) x := fun x => by
    have c : ∀ {Γ : List Ty} (y : Var Γ .f32) (ρ : Env Γ), ρ.get y = x → ((dgfFn b D "").cold (nm b "digammaf_slow") (.var y)).evalM .nearest
        (fun w => ExecFloat.Binary.ofNatBits w) ρ = (dgfFn b D "").run x := fun y ρ h => by
      rw [Exp.evalM_nearest, Fn1.cold_eval, ← h]; rfl
    rw [← Fn1.runM_nearest]
    exact kerIR_evalM (rnEnds b D) .nearest _ (fun y ρ => by simp only [rnEnds, Exp.evalM]; rfl) (fun y ρ => by simp only [rnEnds, Exp.evalM]; rfl) c c
  obtain ⟨-, g2, g3, -, g5, g6, g7⟩ := id hg
  refine spec_of (g := (dgfFn b D "").run) (und := (dgfFn b D "").run) (spe := (dgfFn b D "").run) hg .nearest (last := rndF) (lastT := rndF)
    (pol := ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat) (fun fy _ _ h => ?_) (fun fy h => ?_) (by decide +kernel) g2 g3 g5 g6 g7
    (fun x => .inl (e x)) (fun x h => (e x).trans h)
  all_goals exact rnd_close26 fy (h.trans (le_add_of_nonneg_right (by positivity)))

/-! ## In every mode -/

/-- `speIR`. -/
def speF (x : Binary32) : Binary32 :=
  if decide (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) <<< 1 = 0#32) then
    ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) ^^^ 0xff800000#32).toNat
  else if decide (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x7f800000#32) then x
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

private theorem speF_nan {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) : ExecFloat.Binary.isNaN (speF x) = true := by
  have hu := F32.bits32_lt x
  have hn := F32.nan_ax hx
  rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
  have n : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu]
  unfold speF
  rw [ite_eq_right (fun h => by
      have := congrArg BitVec.toNat (of_decide_eq_true h)
      rw [BitVec.toNat_shiftLeft, n, Nat.shiftLeft_eq, show (0#32).toNat = 0 from rfl] at this
      omega),
    ite_eq_right (fun h => by
      have := congrArg BitVec.toNat (of_decide_eq_true h)
      rw [n, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at this
      omega)]
  decide +kernel

/-- `anyFn`. -/
theorem anyFn_runM (m : Mode) (x : Binary32) :
    anyFn.runM m x = kerM m nrmF rsignW (ExecFloat.Binary.ofNatBits (0x7fc00001#32).toNat) (ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat)
      (speF x) x :=
  kerIR_evalM anyEnds m _ (fun y ρ => nrmIR_evalM m _ y ρ) (fun y ρ => rsignWIR_evalM m _ y ρ) (fun y ρ _ => by simp only [anyEnds, Exp.evalM])
    (fun y ρ h => by subst h; rfl)

/-- **In every mode**: `anyFn`, or the program `c` of round-to-nearest where `anyFn` is undecided. -/
theorem anyFn_spec (c : Certified32) (hc : c.p = 0) (m : Mode) : Spec32 (fun x => Kind.runTryN .f32 c.fn anyFn m x) 0 := by
  have hf := c.sound
  rw [hc] at hf
  refine spec_of (g := c.fn.run) (und := fun _ => ExecFloat.Binary.ofNatBits (0x7fc00001#32).toNat) (spe := speF) hf m
    (last := nrmF) (lastT := rsignW) (pol := ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat) nrm_close (fun {y v} fy h => ?_) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun x => speF_nan) (fun x => ?_) (fun x h => ?_)
  · refine rsignW_pow fy (h.trans ?_)
    have : 0 ≤ 1 / 2 ^ 38 * |v| := by positivity
    rw [add_mul, add_assoc]
    exact le_add_of_nonneg_right (add_nonneg this (by positivity))
  · rw [← anyFn_runM m x]
    unfold Kind.runTryN
    split_ifs
    · exact .inl rfl
    · exact .inr rfl
  · rw [← anyFn_runM m x] at h
    unfold Kind.runTryN
    refine ite_eq_right fun k => ?_
    have k2 := k.2
    change (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (anyFn.runM m x)) == undW32) = false at k2
    rw [h] at k2
    exact absurd k2 (by decide +kernel)

end Mathri.Special.Digamma.F32.Fast
