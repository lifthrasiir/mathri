/-
What `Mathri.Special.Erfinv.F64.AnyMode.Spec` needs of the programs and their tails.
-/
module

public import Mathri.Special.Erfinv.F64.AnyMode.Prog
public import Mathri.Special.Erfinv.F64.AnyMode.Center
public import Mathri.Special.Erfinv.F64.AnyMode.Tail
public import Mathri.Special.Erfinv.F64.AnyMode.Tiny
public import Mathri.Special.Erfcinv.F64.P2.Gen
public import Mathri.Special.Erfinv.Promise
public import Mathri.Promise.Alt64
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.F64.Split
import Mathri.Log.F64.AnyMode.NoFma.Front
import Mathri.Log.F64.CR.NoFma.Ker

@[expose] public section

namespace Mathri.Special.Erfinv.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.Erfinv FloatLib.Floats FloatLib.Numerics
  FloatLib.Floats.Formats.BinaryInterchange Mathri.Log
open Mathri.Exp10m1 (hornerM hornerIR_evalM)
open Mathri.NoFma (hi)
open Mathri.Log.F64.AnyMode.NoFma.Inst (P N)
open Mathri.Special.Erfcinv (ErfcinvSpec64 ErfcinvSpec64CR ErfcinvEnds64)

set_option exponentiation.threshold 2000


/-! ## The terms in the mode `m` -/

private theorem hi27_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (a : Exp Γ .f64)
    (ρ : Env Γ) : (Mathri.Log.LFN.hi27IR a).evalM m pool ρ = hi (a.evalM m pool ρ) 27 := by
  have h := Mathri.Log.LFN.hi27IR_eval (v# 0) pool (.cons (a.evalM m pool ρ) .nil)
  exact h

theorem cenWIR_evalM (m : Mode) (pool : Nat → Binary32) (Z : List ℕ) {Γ : List Ty}
    (t : Exp Γ .f64) (ρ : Env Γ) : (cenWIR Z t).evalM m pool ρ = cenM m Z (t.evalM m pool ρ) := by
  change (cenWBody Z).evalM m pool (.cons (t.evalM m pool ρ) .nil) = _
  unfold cenWBody cenM
  simp only [Exp.evalM, Env.get, hornerIR_evalM, hi27_evalM]

private theorem hornerT_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (v : Exp Γ .f64)
    (ρ : Env Γ) (g : ℕ → Exp Γ .f64) (w : ℕ → ℕ) (h : ∀ k, k < 15 → (g k).evalM m pool ρ = f64w (w k)) :
    ∀ l : List ℕ, (∀ k ∈ l, k < 15) →
      (hornerT v (l.map g)).evalM m pool ρ = hornerM m (v.evalM m pool ρ) (l.map w)
  | [], _ => rfl
  | [k], hl => h k (hl k (by simp))
  | k :: k' :: l, hl => by
    have ih := hornerT_evalM m pool v ρ g w h (k' :: l) (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons] at ih ⊢
    simp only [hornerT, hornerM, Exp.evalM, ih, h k (hl k (by simp))]

private theorem T_len : F64.Data.T.length = 2048 := by decide +kernel

private theorem end_eval (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (ρ : Env Γ)
    {h l : Binary64} (hr : Row m h l) :
    (tailEndIR F64.Data.T).evalM m pool (.cons l (.cons h ρ)) = endM m F64.Data.T h l := by
  obtain ⟨h0, h1⟩ := hr
  set T := F64.Data.T with hTd
  have hT : T.length = 2048 := T_len
  set s := shM m h l with hs
  set r : BitVec 32 := ((bits64 s >>> 49).setWidth 32 - 8176#32) <<< 4 with hr
  have hrn : r.toNat = 16 * rowI s := by
    unfold rowI at h0 h1 ⊢
    have hw := toNatBits_lt64 s
    rw [hr, BitVec.toNat_shiftLeft, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      word64_toNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      show (8176#32 : BitVec 32).toNat = 8176 from rfl]
    omega
  have htab : ∀ k, k < 15 → (T.getD ((r + BitVec.ofNat 32 k).toNat % T.length) 0).toNat =
      tw T (rowI s) k := by
    intro k hk
    unfold tw
    rw [BitVec.toNat_add, hrn, BitVec.toNat_ofNat, hT]
    congr 2; omega
  have hg := fun (v : Binary64) (ρ' : Env _) => hornerT_evalM m pool
    (Γ := .f64 :: .u32 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (v# 0) (.cons v (.cons r ρ'))
    (fun k => tabE T (v# 1) k) (fun k => tw T (rowI s) k)
    (fun k hk => by simp only [tabE, Exp.evalM, Env.get]; rw [htab k hk])
    ((List.range 12).map (· + 3)) (by intro k hk; simp at hk; omega)
  simp only [List.map_map, Function.comp_def] at hg
  unfold endM tailRm polyKm rowW tailEndIR
  simp only [Exp.evalM, Env.get]
  erw [hg]
  rw [← htab 0 (by norm_num), ← htab 1 (by norm_num), ← htab 2 (by norm_num)]
  rfl

private theorem tail_eval (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (u : Exp Γ .f64)
    (ρ : Env Γ) (hr : Row m (lnaH m true P N (u.evalM m pool ρ)) (lnaL m true P N (u.evalM m pool ρ))) :
    (tailWIR F64.Data.T u).evalM m pool ρ = tailDM m F64.Data.T (u.evalM m pool ρ) := by
  change (tailWBody F64.Data.T).evalM m pool (.cons (u.evalM m pool ρ) .nil) = _
  unfold tailWBody tailDM
  rw [show Mathri.Special.Erfinv.F64.AnyMode.P = P from rfl,
    show Mathri.Special.Erfinv.F64.AnyMode.N = N from rfl, lnaCore_evalM]
  simp only [Exp.evalM, Env.get]
  exact end_eval m pool _ hr

theorem sub_eval (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (u : Exp Γ .f64)
    (ρ : Env Γ) (h : (bits64 (u.evalM m pool ρ)).toNat < (0x0010000000000000#64).toNat)
    (hr : let xp := mul64M m (u.evalM m pool ρ) (d64 Mathri.Log2.w2p52)
      Row m (sub64M m (lnaH m true P N xp) (c52M m))
        (add64M m (sub64M m (sub64M m (lnaH m true P N xp) (sub64M m (lnaH m true P N xp) (c52M m)))
          (c52M m)) (sub64M m (lnaL m true P N xp) (mul64M m (d64 lnaW52) (d64 P.wCL))))) :
    (tailAllIR F64.Data.T u).evalM m pool ρ = tailSubM m F64.Data.T (u.evalM m pool ρ) := by
  change (tailAllBody F64.Data.T).evalM m pool (.cons (u.evalM m pool ρ) .nil) = _
  unfold tailAllBody tailSubM
  rw [show Mathri.Special.Erfinv.F64.AnyMode.P = P from rfl,
    show Mathri.Special.Erfinv.F64.AnyMode.N = N from rfl]
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, h]
  rw [lnaCore_evalM]
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, unshiftIR, Env.pushT]
  exact end_eval m pool _ hr

theorem normal_eval (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (u : Exp Γ .f64)
    (ρ : Env Γ) (h : ¬ (bits64 (u.evalM m pool ρ)).toNat < (0x0010000000000000#64).toNat)
    (hr : Row m (lnaH m true P N (u.evalM m pool ρ)) (lnaL m true P N (u.evalM m pool ρ))) :
    (tailAllIR F64.Data.T u).evalM m pool ρ = tailDM m F64.Data.T (u.evalM m pool ρ) := by
  change (tailAllBody F64.Data.T).evalM m pool (.cons (u.evalM m pool ρ) .nil) = _
  unfold tailAllBody tailDM
  rw [show Mathri.Special.Erfinv.F64.AnyMode.P = P from rfl,
    show Mathri.Special.Erfinv.F64.AnyMode.N = N from rfl]
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, h]
  rw [lnaCore_evalM]
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, Env.pushT]
  exact end_eval m pool _ hr

/-! ## The parts -/

/-- A tail in the mode `m` on `0 < U ≤ 1/2` normal, as the programs call it. -/
theorem tail_ok (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (u : Exp Γ .f64)
    (ρ : Env Γ) {U : Binary64} (hU : u.evalM m pool ρ = U) (fU : Fin64 U)
    (hn : 2 ^ (-1022 : ℤ) ≤ val U) (h2 : val U ≤ 1 / 2) :
    Fin64 ((tailWIR F64.Data.T u).evalM m pool ρ) ∧ 2 / 5 ≤ erfcInv (val U) ∧
      |val ((tailWIR F64.Data.T u).evalM m pool ρ) - erfcInv (val U)| ≤
        35 / 10 / 2 ^ 53 * erfcInv (val U) := by
  obtain ⟨f, y, e, r⟩ := tailDM_spec m fU hn h2
  rw [tail_eval m pool u ρ (by rw [hU]; exact r), hU]
  exact ⟨f, y, e⟩

private theorem close35 {z y : ℝ} (y0 : 0 ≤ y) (h : |z - y| ≤ 35 / 10 / 2 ^ 53 * y) :
    |z - y| ≤ 2 ^ (2 : ℤ) * ulp y := by
  refine close_tail (h.trans ?_)
  rw [abs_of_nonneg y0, show u = 1 / 2 ^ 53 by norm_num [u]]
  exact mul_le_mul_of_nonneg_right (by norm_num) y0

private theorem m1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 53 := by
  rw [show (1 : ℝ) / 2 ^ 53 = 2 ^ (-53 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)

private theorem wa_one : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
private theorem wa_half : wordAbs 0x3fe0000000000000 = 1 / 2 := by unfold wordAbs; norm_num
private theorem wa_tiny : wordAbs 0x3e40000000000000 = 1 / 2 ^ 27 := by unfold wordAbs; norm_num

/-- `1 - |x|` is exact from `1/2` on, in every mode. -/
theorem one_sub (m : Mode) {x : Binary64} (fx : Fin64 x)
    (h0 : 0x3fe0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000) :
    Fin64 (sub64M m (f64w wOne64) (d64 (absW x).toNat)) ∧
      val (sub64M m (f64w wOne64) (d64 (absW x).toNat)) = 1 - |val x| ∧ 1 / 2 ≤ |val x| ∧
      |val x| ≤ 1 - 1 / 2 ^ 53 := by
  obtain ⟨fa, -, va, vx⟩ := sp64_abs fx (by omega)
  have l0 := word_ge fx (c := 0x3fe0000000000000) (by norm_num) (by omega)
  have l1 := (word_cmp fx (c := 0x3ff0000000000000) (by norm_num)).1 h1
  rw [wa_half] at l0
  rw [wa_one] at l1
  obtain ⟨f1, v1⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  change Fin64 (f64w wOne64) at f1
  change val (f64w wOne64) = _ at v1
  push_cast at v1
  have hv : val (d64 (absW x).toNat) = |val x| := by rw [va, vx]
  -- `|x| = M·2^-53`
  have hE : ExecFloat.Binary.toNatBits x % 2 ^ 63 / 2 ^ 52 = 1022 := by omega
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 63 % 2 ^ 52 := ⟨_, rfl⟩
  have hx : |val x| = (M : ℝ) * 2 ^ (-53 : ℤ) := by
    rw [vx]; unfold wordAbs; rw [hE, ← hM]; norm_num
  have hM1 : 2 ^ 52 ≤ M := by omega
  have hM2 : M < 2 ^ 53 := by
    have := Nat.mod_lt (ExecFloat.Binary.toNatBits x % 2 ^ 63) (show 0 < 2 ^ 52 by norm_num); omega
  have hg : OnGrid (1 - |val x|) := by
    refine ⟨2 ^ 53 - (M : ℤ), -53, ?_, ?_, by norm_num⟩
    · rw [hx]; push_cast; rw [sub_mul]; norm_num
    · rw [abs_lt]; constructor <;> omega
  have le53 : |val x| ≤ 1 - 1 / 2 ^ 53 := by
    have : (M : ℝ) ≤ 2 ^ 53 - 1 := by
      have : M ≤ 2 ^ 53 - 1 := by omega
      have := (Nat.cast_le (α := ℝ)).2 this
      rw [Nat.cast_sub (show 1 ≤ 2 ^ 53 by norm_num)] at this; push_cast at this ⊢; linarith only [this]
    rw [hx, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    rw [sub_mul, one_mul, mul_one_div_cancel (by positivity)] at this
    exact this
  obtain ⟨f, v⟩ := subM_exact m (a := f64w wOne64) (b := d64 (absW x).toNat) f1 fa (by
    rw [v1, hv, abs_of_pos (by linarith only [l1])]; exact le_trans (by linarith only [l0]) big)
    (by rw [v1, hv]; exact hg)
  exact ⟨f, by rw [show val (sub64M m (f64w wOne64) (d64 (absW x).toNat)) = _ from v, v1, hv], l0,
    le53⟩

/-- The sign goes back in. -/
theorem sgn_close {x r : Binary64} (fx : Fin64 x) (fr : Fin64 r) (hx1 : |val x| < 1)
    (h : |val r - erfInv (|val x|)| ≤ 2 ^ (2 : ℤ) * ulp (erfInv (|val x|))) :
    Fin64 (a64Sgn r x) ∧ |val (a64Sgn r x) - erfInv (val x)| ≤ 2 ^ (2 : ℤ) * ulp (erfInv (val x)) := by
  obtain ⟨s1, s2, -, -⟩ := val_word_sign x fx
  rw [sp64_sgn]
  split_ifs with hs
  · rw [abs_of_nonneg (s1 hs)] at h; exact ⟨fr, h⟩
  · have hneg := s2 (by omega)
    refine ⟨neg_fin fr, ?_⟩
    have e : erfInv (val x) = -erfInv (|val x|) := by
      rw [abs_of_nonpos hneg, erfInv_neg (by exact hx1), neg_neg]
    rw [val_neg fr, e, ulp_neg, show -val r - -erfInv (|val x|) = -(val r - erfInv (|val x|)) by ring,
      abs_neg]
    exact h

/-! ## `erfinv` -/

abbrev poolW : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

end Mathri.Special.Erfinv.F64.AnyMode
