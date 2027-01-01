/-
The last rounding of a faithful binary32 program in the caller's rounding mode, with the hardware's conversion and not
on the words (`Mathri.F32.rndWF`): a binary64 `y` within `2^-26` of `v > 0` is first multiplied by `1 + δ`, where `δ` is
`2^-25` in the modes that round down and `-2^-25` in those that round up. The product lies on the side of `v` that the
conversion moves it away from, so that the result is within an ulp of `v` (`close_dir`, `close_top`). In
round-to-nearest `δ = 0`.

`dirIR` finds `1 + δ` from the mode: with `c = 1.5·2^27`, whose last bit is `2^-25`, the roundings of `c + 2^-30` and
`c - 2^-30` tell it. It depends on no argument, and can be multiplied in where the program has time for it. `dirSIR`
is the same for the sign `s`, `±(1 + δ)`.
-/
module

public import Mathri.Special.BesselI.F32.Rel
public import Mathri.Special.BesselI.F32.Top
public import Mathri.IR.Mode
public import Mathri.F64.Mode
import Mathri.F32.EFT
import Mathri.F32.RoundUlp
import Mathri.F32.CellIn
import Mathri.F64.Exact
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Special.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open Mathri.Special.BesselI.F32

set_option exponentiation.threshold 2000

/-! ## The factor -/

/-- `1 + δ`. -/
def dirIR {Γ : List Ty} : Exp Γ .f64 :=
  .sub64 (.sub64 (.f64 0x41b8000001000000) (.add64 (.f64 0x41a8000000000000) (.f64 0x3e10000000000000)))
    (.sub64 (.f64 0x41a8000000000000) (.f64 0x3e10000000000000))

/-- `dirIR` in the mode `m`. -/
def dirM (m : Mode) : Binary64 :=
  sub64M m (sub64M m (ExecFloat.Binary.ofNatBits 0x41b8000001000000)
      (add64M m (ExecFloat.Binary.ofNatBits 0x41a8000000000000) (ExecFloat.Binary.ofNatBits 0x3e10000000000000)))
    (sub64M m (ExecFloat.Binary.ofNatBits 0x41a8000000000000) (ExecFloat.Binary.ofNatBits 0x3e10000000000000))

theorem dirIR_evalM (m : Mode) {Γ : List Ty} (ρ : Env Γ) :
    (dirIR : Exp Γ .f64).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = dirM m := rfl

/-- `δ`. -/
noncomputable def dl : Mode → ℝ
  | .nearest | .nearestAway => 0
  | .up | .away => -(1 / 2 ^ 25)
  | .down | .towardZero => 1 / 2 ^ 25

theorem dl_abs (m : Mode) : |dl m| ≤ 1 / 2 ^ 25 := by
  cases m <;> simp [dl]

theorem dirM_spec (m : Mode) : Fin64 (dirM m) ∧ val (dirM m) = 1 + dl m := by
  have h0 : ∀ m : Mode, dl m = 0 → dirM m = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 →
      Fin64 (dirM m) ∧ val (dirM m) = 1 + dl m := fun m e h => by
    obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    rw [h, e]; exact ⟨f, by rw [v]; norm_num⟩
  have h1 : ∀ m : Mode, dl m = 1 / 2 ^ 25 → dirM m = ExecFloat.Binary.ofNatBits 0x3ff0000008000000 →
      Fin64 (dirM m) ∧ val (dirM m) = 1 + dl m := fun m e h => by
    obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000008000000) (q := 1 + 1 / 2 ^ 25) (by decide +kernel)
    rw [h, e]; exact ⟨f, by rw [v]; norm_num⟩
  have h2 : ∀ m : Mode, dl m = -(1 / 2 ^ 25) → dirM m = ExecFloat.Binary.ofNatBits 0x3feffffff0000000 →
      Fin64 (dirM m) ∧ val (dirM m) = 1 + dl m := fun m e h => by
    obtain ⟨f, v⟩ := of_decodes (w := 0x3feffffff0000000) (q := 1 - 1 / 2 ^ 25) (by decide +kernel)
    rw [h, e]; exact ⟨f, by rw [v]; norm_num⟩
  cases m
  · exact h0 _ rfl (by decide +kernel)
  · exact h0 _ rfl (by decide +kernel)
  · exact h1 _ rfl (by decide +kernel)
  · exact h2 _ rfl (by decide +kernel)
  · exact h1 _ rfl (by decide +kernel)
  · exact h2 _ rfl (by decide +kernel)

/-! ## The rounding -/

private theorem up_ge (z : ℝ) : z ≤ Model.roundAt F32.fmt z .up := by
  rw [Model.roundAt_eq_round]
  exact (round_ceil_point (β := FloatLib.Numerics.binaryRadix) (fexp := Model.fexpOf F32.fmt) z).2.1

private theorem down_le (z : ℝ) : Model.roundAt F32.fmt z .down ≤ z := by
  rw [Model.roundAt_eq_round]
  exact (round_floor_point (β := FloatLib.Numerics.binaryRadix) (fexp := Model.fexpOf F32.fmt) z).2.1

/-- What the rounding in the mode `m` needs of `z` near `v ≥ 0`. -/
def Side (m : Mode) (z v : ℝ) : Prop :=
  match m with
  | .nearest | .nearestAway => |z - v| ≤ 1 / 2 ^ 25 * v
  | .up | .away => v - 1 / 2 ^ 24 * v ≤ z ∧ z ≤ v
  | .down | .towardZero => v ≤ z ∧ z ≤ v + 1 / 2 ^ 24 * v

theorem side_of {m : Mode} {z v : ℝ} (h : |z - v * (1 + dl m)| ≤ 5 / 2 ^ 28 * v) : Side m z v := by
  obtain ⟨a, b⟩ := abs_le.1 h
  cases m <;> simp only [Side, dl] at a b ⊢ <;> norm_num at a b ⊢
  · rw [abs_le]; constructor <;> linarith only [a, b]
  · rw [abs_le]; constructor <;> linarith only [a, b]
  all_goals constructor <;> linarith only [a, b]

theorem round_side {m : Mode} {z v : ℝ} (v0 : 0 ≤ v) (z0 : 0 ≤ z) (h : Side m z v) :
    |Model.roundAt F32.fmt z m - v| ≤ F32.ulp v := by
  have hu := F32.ulp_ge v
  rw [abs_of_nonneg v0, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu
  -- rounding up, from below
  have hU : v - 1 / 2 ^ 24 * v ≤ z → z ≤ v → |Model.roundAt F32.fmt z .up - v| ≤ F32.ulp v := fun a b => by
    have h1 := Model.roundAt_mono F32.fmt b .up
    have h2 := (abs_le.1 (F32.roundAt_err_ulp .up v)).2
    have h3 := up_ge z
    rw [abs_le]; constructor <;> linarith only [h1, h2, h3, a, hu]
  have hD : v ≤ z → z ≤ v + 1 / 2 ^ 24 * v → |Model.roundAt F32.fmt z .down - v| ≤ F32.ulp v := fun a b => by
    have h1 := Model.roundAt_mono F32.fmt a .down
    have h2 := (abs_le.1 (F32.roundAt_err_ulp .down v)).1
    have h3 := down_le z
    rw [abs_le]; constructor <;> linarith only [h1, h2, h3, b, hu]
  have hN : |z - v| ≤ 1 / 2 ^ 25 * v → |z - v| ≤ F32.ulp v / 2 := fun a => by
    norm_num at a hu ⊢; linarith only [a, hu]
  cases m with
  | nearest => exact F32.faithful (hN h)
  | nearestAway =>
    refine F32.faithful_of_le ?_ (hN h)
    have hpt : RoundNearestPoint (GenericRepresentable FloatLib.Numerics.binaryRadix (Model.fexpOf F32.fmt)) z
        (Model.roundAt F32.fmt z .nearestAway) := by
      rw [Model.roundAt_nearestAway]; exact round_toNearest_point _ z
    have e := hpt.2 _ ((F32.onGrid_iff _).2 (F32.onGrid_roundAt z))
    exact e
  | up => exact hU h.1 h.2
  | down => exact hD h.1 h.2
  | towardZero =>
    rw [Model.roundAt_of_nonneg F32.fmt (by decide) (by decide) z0]; exact hD h.1 h.2
  | away =>
    rw [Model.roundAt_of_nonneg F32.fmt (by decide) (by decide) z0]; exact hU h.1 h.2

/-- **The last rounding**: `z` near `v·(1 + δ)`, below the largest finite binary32. -/
theorem close_dir {m : Mode} {z : Binary64} {v : ℝ} (h : Rl z (v * (1 + dl m)) (1 / 2 ^ 26 + 1 / 2 ^ 32)) (v0 : 0 ≤ v)
    (hm : |val z| ≤ 16777215 * 2 ^ 104) : Pow.Close32 (rndM m z) v 0 := by
  have hz : |val z - v * (1 + dl m)| ≤ 5 / 2 ^ 28 * v := by
    refine h.2.trans ?_
    have a := mul_le_mul_of_nonneg_left (abs_le.1 (dl_abs m)).2 v0
    norm_num at a ⊢; linarith only [a, v0]
  have z0 : 0 ≤ val z := by
    have a := mul_le_mul_of_nonneg_left (abs_le.1 (dl_abs m)).1 v0
    have b := (abs_le.1 hz).1
    norm_num at a b; linarith only [a, b, v0]
  obtain ⟨f, e⟩ := F32.rndM_roundAt m h.1 (by rw [F32.posMax_eq]; exact_mod_cast hm)
  left
  rw [zpow_zero, one_mul, e]
  exact ⟨f, round_side v0 z0 (side_of hz)⟩

/-! ## Values that may overflow -/

/-- `z ≥ 0` rounded in the caller's mode, `+∞` from the largest finite binary32 on. -/
def topDIR {Γ : List Ty} : Exp (.f64 :: Γ) .f32 :=
  .let_ "r" (.rnd (v# 0)) (.let_ "i" (.ofBits (.word 0x7f800000#32)) (.ite (.lt64 (v# 2) (.f64 wMax)) (v# 1) (v# 0)))

/-- `topDIR` in the mode `m`. -/
def topDM (m : Mode) (z : Binary64) : Binary32 :=
  if z < (ExecFloat.Binary.ofNatBits wMax : Binary64) then rndM m z
  else ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat

theorem topDIR_evalM (m : Mode) {Γ : List Ty} (z : Binary64) (ρ : Env Γ) :
    topDIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons z ρ) = topDM m z := by
  simp only [topDIR, topDM, Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

/-- `close_dir`, where the value may overflow. -/
theorem close_top {m : Mode} {z : Binary64} {v : ℝ} (h : Rl z (v * (1 + dl m)) (1 / 2 ^ 26 + 1 / 2 ^ 32)) (v0 : 0 ≤ v) :
    Pow.Close32 (topDM m z) v 0 := by
  obtain ⟨fM, vM⟩ := of_decodes (w := wMax) (q := 16777215 * 2 ^ 104) (by decide +kernel)
  push_cast at vM
  have a1 := mul_le_mul_of_nonneg_left (abs_le.1 (dl_abs m)).1 v0
  have a2 := mul_le_mul_of_nonneg_left (abs_le.1 (dl_abs m)).2 v0
  obtain ⟨b1, b2⟩ := abs_le.1 h.2
  unfold topDM
  by_cases c : z < (ExecFloat.Binary.ofNatBits wMax : Binary64)
  · rw [ite_eq_left c]
    have := (lt_iff h.1 fM).1 c
    rw [vM] at this
    refine close_dir h v0 ?_
    rw [abs_le]
    refine ⟨?_, this.le⟩
    norm_num at a1 a2 b1 ⊢; linarith only [a1, a2, b1, v0]
  · rw [ite_eq_right c]
    have h1 : (16777215 : ℝ) * 2 ^ 104 ≤ val z := by
      rw [← vM]; exact not_lt.1 fun h' => c ((lt_iff h.1 fM).2 h')
    have v1 : 0 < v := by
      rcases v0.lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at b2; norm_num at h1 b2; linarith only [h1, b2]
    right
    refine ⟨?_, ?_⟩
    · rw [Pow.infOf32, ite_eq_right (not_lt.2 v0)]; rfl
    · rw [Pow.max32, abs_of_pos v1, zpow_zero, one_mul]
      have u1 := F32.ulp_ge v
      rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num, abs_of_pos v1] at u1
      norm_num at h1 u1 a2 b2 ⊢
      linarith only [h1, u1, a2, b2, v1]

/-- The factor as an operand of a product. -/
theorem dir_rl (m : Mode) : Rl (dirM m) (1 + dl m) 0 :=
  ⟨(dirM_spec m).1, by rw [(dirM_spec m).2]; simp⟩

theorem dir_pos (m : Mode) : 1 / 2 ≤ 1 + dl m ∧ 1 + dl m ≤ 2 := by
  obtain ⟨a, b⟩ := abs_le.1 (dl_abs m)
  norm_num at a b ⊢; constructor <;> linarith only [a, b]

/-- A factor within `e` times the factor of the mode. -/
theorem Rl.dir {y : Binary64} {v e : ℝ} (m : Mode) (h : Rl y v e) (e0 : 0 ≤ e) (he : e ≤ 1 / 2 ^ 20) (v0 : 1 / 2 ^ 899 ≤ v)
    (v1 : v ≤ 2 ^ 899) : Rl (mul64M m y (dirM m)) (v * (1 + dl m)) (e + 1 / 2 ^ 38) := by
  obtain ⟨d0, d1⟩ := dir_pos m
  have vp : 0 < v := lt_of_lt_of_le (by positivity) v0
  have := h.mulM m (dir_rl m) e0 le_rfl he (by norm_num) vp (by linarith only [d0])
    (le_trans (by norm_num) (mul_le_mul v0 d0 (by norm_num) vp.le))
    ((mul_le_mul v1 d1 (by linarith only [d0]) (by positivity)).trans (by norm_num))
  rwa [add_zero] at this

/-! ## With the factor or without -/

/-- `y`, times the factor of the mode if `md`. -/
def mdM (m : Mode) (md : Bool) (y : Binary64) : Binary64 := if md then mul64M m y (dirM m) else y

/-- `mdM` as a program. -/
def mdIR (md : Bool) {Γ : List Ty} (y : Exp Γ .f64) : Exp Γ .f64 := if md then .mul64 y dirIR else y

theorem mdIR_evalM (m : Mode) (md : Bool) {Γ : List Ty} (y : Exp Γ .f64) (ρ : Env Γ) :
    (mdIR md y).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      mdM m md (y.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  cases md <;> rfl

/-- The factor of `mdM`. -/
noncomputable def mdR (m : Mode) (md : Bool) : ℝ := if md then 1 + dl m else 1

theorem mdR_pos (m : Mode) (md : Bool) : 1 / 2 ≤ mdR m md ∧ mdR m md ≤ 2 := by
  cases md
  · norm_num [mdR]
  · exact dir_pos m

theorem md_rl (m : Mode) (md : Bool) {y : Binary64} {v e : ℝ} (h : Rl y v e) (e0 : 0 ≤ e) (he : e ≤ 1 / 2 ^ 20)
    (v0 : 1 / 2 ^ 899 ≤ v) (v1 : v ≤ 2 ^ 899) : Rl (mdM m md y) (v * mdR m md) (e + 1 / 2 ^ 38) := by
  cases md
  · simp only [mdM, mdR, Bool.false_eq_true, ite_false, mul_one]
    exact h.mono (le_trans (by positivity) v0) (le_add_of_nonneg_right (by positivity))
  · simp only [mdM, mdR, ite_true]
    exact Rl.dir m h e0 he v0 v1

/-- The last rounding of a value that stays below `2^125`, in the caller's mode with the factor, in round-to-nearest
without. -/
theorem close_md {m : Mode} {md : Bool} (hm : md = true ∨ m = .nearest) {z : Binary64} {v : ℝ}
    (h : Rl z (v * mdR m md) (1 / 2 ^ 26)) (v0 : 0 ≤ v) (v1 : v ≤ 2 ^ 125) : Pow.Close32 (rndM m z) v 0 := by
  cases md with
  | true =>
    simp only [mdR, ite_true] at h
    obtain ⟨d0, d1⟩ := dir_pos m
    refine close_dir (h.mono (mul_nonneg v0 (by linarith only [d0])) (by norm_num)) v0 ?_
    have a := mul_le_mul v1 d1 (by linarith only [d0]) (by positivity)
    have b := mul_nonneg v0 (by linarith only [d0] : 0 ≤ 1 + dl m)
    obtain ⟨b1, b2⟩ := abs_le.1 h.2
    rw [abs_le]
    norm_num at a b1 b2 ⊢
    constructor <;> linarith only [a, b, b1, b2]
  | false =>
    obtain rfl : m = .nearest := by simpa using hm
    simp only [mdR, Bool.false_eq_true, ite_false, mul_one] at h
    exact h.rnd v0 le_rfl

/-! ## Signed values -/

/-- `±(1 + δ)` for the sign bit `s` of the result: what an odd function multiplies its absolute value by. -/
def dirSIR {Γ : List Ty} (s : Exp Γ .u64) : Exp Γ .f64 :=
  .let_ "sg" s <| .let_ "c" (.ofBits64 (.xor (v# 0) (.word 0x41a8000000000000#64))) <|
  .sub64 (.sub64 (.ofBits64 (.xor (v# 1) (.word 0x41b8000001000000#64))) (.add64 (v# 0) (.f64 0x3e10000000000000)))
    (.sub64 (v# 0) (.f64 0x3e10000000000000))

/-- `dirSIR` in the mode `m`. -/
def dirSM (m : Mode) (s : BitVec 64) : Binary64 :=
  sub64M m (sub64M m (ExecFloat.Binary.ofNatBits (s ^^^ 0x41b8000001000000#64).toNat)
      (add64M m (ExecFloat.Binary.ofNatBits (s ^^^ 0x41a8000000000000#64).toNat) (ExecFloat.Binary.ofNatBits 0x3e10000000000000)))
    (sub64M m (ExecFloat.Binary.ofNatBits (s ^^^ 0x41a8000000000000#64).toNat) (ExecFloat.Binary.ofNatBits 0x3e10000000000000))

theorem dirSIR_evalM (m : Mode) {Γ : List Ty} (s : Exp Γ .u64) (ρ : Env Γ) :
    (dirSIR s).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      dirSM m (s.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) := rfl

theorem dirSM_zero (m : Mode) : dirSM m 0#64 = dirM m := by
  unfold dirSM dirM
  rw [show (0#64 ^^^ 0x41b8000001000000#64).toNat = 0x41b8000001000000 by decide,
    show (0#64 ^^^ 0x41a8000000000000#64).toNat = 0x41a8000000000000 by decide]

theorem dirSM_neg (m : Mode) : Fin64 (dirSM m 0x8000000000000000#64) ∧
    val (dirSM m 0x8000000000000000#64) = -(1 + dl m.negate) := by
  have key : ∀ (m : Mode) (w : ℕ) (q : ℚ), decodes w q = true → (q : ℝ) = -(1 + dl m.negate) →
      dirSM m 0x8000000000000000#64 = ExecFloat.Binary.ofNatBits w →
      Fin64 (dirSM m 0x8000000000000000#64) ∧ val (dirSM m 0x8000000000000000#64) = -(1 + dl m.negate) :=
    fun m w q h e h' => by obtain ⟨f, v⟩ := of_decodes h; rw [h']; exact ⟨f, v.trans e⟩
  cases m
  · exact key _ 0xbff0000000000000 (-1) (by decide +kernel) (by simp [dl]) (by decide +kernel)
  · exact key _ 0xbff0000000000000 (-1) (by decide +kernel) (by simp [dl]) (by decide +kernel)
  · exact key _ 0xbff0000008000000 (-(1 + 1 / 2 ^ 25)) (by decide +kernel) (by simp [dl]) (by decide +kernel)
  · exact key _ 0xbff0000008000000 (-(1 + 1 / 2 ^ 25)) (by decide +kernel) (by simp [dl]) (by decide +kernel)
  · exact key _ 0xbfeffffff0000000 (-(1 - 1 / 2 ^ 25)) (by decide +kernel) (by simp [dl]; norm_num) (by decide +kernel)
  · exact key _ 0xbfeffffff0000000 (-(1 - 1 / 2 ^ 25)) (by decide +kernel) (by simp [dl]; norm_num) (by decide +kernel)

private theorem ulp_neg (v : ℝ) : F32.ulp (-v) = F32.ulp v := by
  exact le_antisymm (Model.ulpAt_mono F32.fmt (by rw [abs_neg])) (Model.ulpAt_mono F32.fmt (by rw [abs_neg]))

/-- **The last rounding of an odd function**: `y` near `v ≥ 0` times `±(1 + δ)`, for the sign `σ`. -/
theorem close_sgn (m : Mode) {y : Binary64} {v e : ℝ} (h : Rl y v e) (e0 : 0 ≤ e) (he : e ≤ 1 / 2 ^ 26 + 1 / 2 ^ 34)
    (v0 : 1 / 2 ^ 899 ≤ v) (v1 : v ≤ 2 ^ 128 * (1 - 29 / 2 ^ 28)) (neg : Bool) :
    Pow.Close32 (rndM m (mul64M m y (dirSM m (if neg then 0x8000000000000000#64 else 0#64)))) (if neg then -v else v) 0 := by
  have vp : 0 < v := lt_of_lt_of_le (by positivity) v0
  have v2 : v ≤ 2 ^ 899 := v1.trans (by norm_num)
  cases neg with
  | false =>
    simp only [Bool.false_eq_true, ite_false, dirSM_zero]
    have k := (Rl.dir m h e0 (he.trans (by norm_num)) v0 v2).mono (f := 1 / 2 ^ 26 + 1 / 2 ^ 32)
      (mul_nonneg vp.le (by linarith only [(dir_pos m).1])) (by norm_num at he ⊢; linarith only [he])
    refine close_dir k vp.le ?_
    have a2 := mul_le_mul_of_nonneg_left (abs_le.1 (dl_abs m)).2 vp.le
    have a1 := mul_le_mul_of_nonneg_left (abs_le.1 (dl_abs m)).1 vp.le
    obtain ⟨b1, b2⟩ := abs_le.1 k.2
    rw [abs_le]; norm_num at a1 a2 b1 b2 v1 ⊢
    constructor <;> linarith only [a1, a2, b1, b2, v1, vp]
  | true =>
    simp only [ite_true]
    obtain ⟨fM, vM⟩ := dirSM_neg m
    have a2 := mul_le_mul_of_nonneg_left (abs_le.1 (dl_abs m.negate)).2 vp.le
    have a1 := mul_le_mul_of_nonneg_left (abs_le.1 (dl_abs m.negate)).1 vp.le
    obtain ⟨d0, d1⟩ := dir_pos m.negate
    generalize hd' : dl m.negate = d at *
    generalize dirSM m 0x8000000000000000#64 = M at *
    obtain ⟨p0, p1⟩ := h.pos (he.trans (by norm_num)) vp
    have y0 : 0 < val y := by linarith only [p0, vp]
    have pb : |val y * val M| ≤ 4 * v := by
      rw [vM, abs_mul, abs_neg, abs_of_pos y0, abs_of_pos (by linarith only [d0] : 0 < 1 + d)]
      exact (mul_le_mul p1 d1 (by linarith only [d0]) (by linarith only [vp])).trans (le_of_eq (by ring))
    obtain ⟨fz, ez⟩ := mulM_err m h.1 fM (pb.trans (by
      refine le_trans (b := (2 : ℝ) ^ (130 : ℤ)) ?_ (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
      norm_num at v1 ⊢; linarith only [v1]))
    change Fin64 (mul64M m y M) at fz
    change |val (mul64M m y M) - _| ≤ _ at ez
    generalize mul64M m y M = z at fz ez ⊢
    have hu : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
    have hη : 2 * η ≤ 1 / 2 ^ 60 * v := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left v0 (by positivity)); norm_num [η]
    have ey' : |val y * (1 + d) - v * (1 + d)| ≤ (1 + 1 / 2 ^ 25) * (e * v) := by
      rw [← sub_mul, abs_mul, abs_of_pos (by linarith only [d0] : 0 < 1 + d), mul_comm]
      have hd : 1 + d ≤ 1 + 1 / 2 ^ 25 := by
        by_contra hc
        have := mul_lt_mul_of_pos_left (not_le.1 hc) vp
        norm_num at this a2; linarith only [this, a2]
      exact mul_le_mul hd h.2 (abs_nonneg _) (by norm_num)
    have ev : e * v ≤ (1 / 2 ^ 26 + 1 / 2 ^ 34) * v := mul_le_mul_of_nonneg_right he vp.le
    rw [hu] at ez
    rw [vM] at ez pb
    have hz : |-val z - v * (1 + d)| ≤ 5 / 2 ^ 28 * v := by
      obtain ⟨b1, b2⟩ := abs_le.1 ez
      obtain ⟨c1, c2⟩ := abs_le.1 ey'
      rw [abs_le]
      norm_num at b1 b2 c1 c2 pb ev hη ⊢
      constructor <;> linarith only [b1, b2, c1, c2, pb, ev, hη, vp]
    obtain ⟨q1, q2⟩ := abs_le.1 hz
    have z0 : 0 ≤ -val z := by norm_num at q1 a1; linarith only [q1, a1, vp]
    obtain ⟨f, r⟩ := F32.rndM_roundAt m fz (by
      rw [F32.posMax_eq, ← abs_neg, abs_of_nonneg z0]
      norm_num at q2 a2 v1 ⊢; linarith only [q2, a2, v1, vp])
    left
    refine ⟨f, ?_⟩
    have g := round_side (m := m.negate) vp.le z0 (side_of (by rw [hd']; exact hz))
    have e : Model.roundAt F32.fmt (val z) m = -Model.roundAt F32.fmt (-val z) m.negate := by
      have := Model.roundAt_neg F32.fmt (-val z) m
      rwa [neg_neg] at this
    rw [zpow_zero, one_mul, r, e, ulp_neg, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]
    exact g

/-- `0`, for a value below half the least subnormal. -/
theorem top_small {m : Mode} {z : Binary64} {v : ℝ} (fz : Fin64 z) (hz : val z = 0) (v0 : 0 ≤ v) (hv : v ≤ 1 / 2 ^ 152) :
    Pow.Close32 (topDM m z) v 0 := by
  obtain ⟨fM, vM⟩ := of_decodes (w := wMax) (q := 16777215 * 2 ^ 104) (by decide +kernel)
  push_cast at vM
  have c : z < (ExecFloat.Binary.ofNatBits wMax : Binary64) := (lt_iff fz fM).2 (by rw [vM, hz]; positivity)
  unfold topDM
  rw [ite_eq_left c]
  obtain ⟨f, e⟩ := F32.rndM_roundAt m fz (by rw [F32.posMax_eq, hz, abs_zero]; positivity)
  left
  refine ⟨f, ?_⟩
  have g : Model.roundAt F32.fmt (0 : ℝ) m = 0 := Model.roundAt_of_genericFormat F32.fmt
    ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num, by norm_num⟩) m
  rw [e, hz, g, zpow_zero, one_mul, zero_sub, abs_neg, abs_of_nonneg v0]
  obtain ⟨c, c1, c2, -⟩ := F32.ulp_spec v
  rw [c2]
  exact hv.trans (le_trans (by norm_num) (zpow_le_zpow_right₀ (by norm_num) c1 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ c))

end Mathri.Special.F32
