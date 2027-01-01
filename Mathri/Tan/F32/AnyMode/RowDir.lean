/-
`tanf` in the directed modes on the row kernel, for `2^-12 ≤ |x| < 2^20` (docs/tanf.md): the reduction of
`Mathri.Sin.Row.rdM` by steps of 1/128 and the quotient `Mathri.Tan.Row.ktanM`, in the caller's mode, behind the
exceptions of the CellPoly program (`Mathri.Tan.tcpExc`, the same table). Every other `|x|`, and `W0`, which the kernel
gets wrong in some mode though no exception of CellPoly, runs another program `g`.

The value before the last rounding is within `(2^-47 - 2^-60)·|tan x|` of `tan x` (`kerT_err`), which the axiom
`tanf_cell` allows; at each of its listed inputs it is evaluated, and rounds as the kernel of the CellPoly program does
(`dirNearOK`).
-/
module

public import Mathri.IR.Cold
public import Mathri.Sin.F32.AnyMode.RowDir
public import Mathri.Tan.F32.AnyMode.Row
public import Mathri.Tan.F32.CR.CellPoly.Spec
import Mathri.Tan.F32.CR.RowFn
import Mathri.F32.CellNeg
import Mathri.F32.Hard
import Mathri.F32.Word
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.PiBounds
import Mathri.Tan.F32.Lower

@[expose] public section

namespace Mathri.Tan.Row

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Sin Mathri.Tan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Sin.Row (rdM rdIR rdIR_evalM rdM_err rdOK_128 dirIn dirIn_spec)

/-! ## The program -/

/-- The value before the last rounding. -/
def kerT (m : Mode) (x : Binary32) : Binary64 :=
  let q := rdM m 0x40445f306dc9c883 0x3f80000000000000 x
  ktanM m ((q.2 &&& 127#32) <<< 2) q.1

/-- The function in the mode `m`, over `g`. -/
def dirF (m : Mode) (W0 : BitVec 32) (E : List (ℕ × ℕ)) (g : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if dirIn ux then
    if ux &&& 0x7fffffff#32 = W0 then g x else tcpExc m E (ux &&& 0x7fffffff#32) ux (rndM m (kerT m x))
  else g x

/-- The kernel in the context `[ax, ux, x]`. -/
def kerTIR : Exp [.u32, .u32, .f32] .f32 :=
  rdIR 0x40445f306dc9c883 0x3f80000000000000 (v# 2)
    (.note (.rem "i4 = 4*(k mod 128): first table entry of the row (4 coefficients per row).") <|
     .let_ "i4" (.shl (.and (v# 1) (.word 127#32)) 2) (.rnd ktanIR))

/-- The program. -/
def dirIR (W0 : BitVec 32) (E : List (ℕ × ℕ)) (H : ExHash) (g : Fn1) (cold : String) : Exp [.f32] .f32 :=
  .note (.rem "The directed modes, 2^-12 <= |x| < 2^20; other x, and one |x| that the kernel gets wrong,") <|
  .note (.rem "go to the general program.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.expect (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x39800000#32)) (.word 0x10000000#32)) true)
    (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
      (.ite (.expect (.eq (v# 0) (.word W0)) false) (g.cold cold (v# 2)) (tcpExcIR H E kerTIR)))
    (g.cold cold (v# 1)))

private theorem kerTIR_evalM (m : Mode) (ax ux : BitVec 32) (x : Binary32) :
    kerTIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x .nil))) = rndM m (kerT m x) := by
  rw [kerTIR, rdIR_evalM m _ _ _ _ _ x rfl]; rfl

theorem dirIR_runM (m : Mode) (W0 : BitVec 32) {E : List (ℕ × ℕ)} {H : ExHash} (hok : cpHashOK H E = true)
    (g : Fn1) (cold name : String) : (⟨name, dirIR W0 E H g cold⟩ : Fn1).runM m = dirF m W0 E (g.runM m) := by
  funext x
  unfold Fn1.runM dirIR dirF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  change (if dirIn _ then _ else _) = _
  by_cases h : dirIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
  · rw [ite_eq_left h, ite_eq_left h, tcpExcIR_evalM m hok, kerTIR_evalM]; rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

/-! ## The value -/

/-- The errors added up, on the magnitudes: `C = |cos x|`, `T = |tan x|`, `W = (1 + T)/C`; the
kernel's tangent `T1` and cosine `C1`, at an argument off by `δ`. -/
private theorem budget {C T W T1 C1 X δ d e : ℝ} (hC : 1 / 2 ^ 32 ≤ C) (hC9 : C ≤ 1) (hT0 : 0 ≤ T) (hS : T * C ≤ 1)
    (hSC : 1 / 2 ^ 32 ≤ T * C * C) (hW : W = (1 + T) / C) (hWC : 1 ≤ C * (1 + T)) (hX : 0 ≤ X) (hX1 : X ≤ 1048576)
    (hδ : δ ≤ 16.02 / 2 ^ 53 * (T * C * C) + X / 2 ^ 103)
    (hC1 : (1 - 1 / 2 ^ 38) * C ≤ C1) (hd : d ≤ (1 + 1 / 2 ^ 37) * (δ / C ^ 2)) (hT1 : T1 ≤ T + d)
    (he : e ≤ 23.2 / 2 ^ 53 * T1 + 1 / 2 ^ 199 * ((1 + T1) / C1)) :
    e + d ≤ (1 / 2 ^ 47 - 1 / 2 ^ 60) * T := by
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) hC
  have hC10 : 0 < C1 := by linarith only [hC1, hC0]
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have h1 : δ / C ^ 2 ≤ 16.02 / 2 ^ 53 * T + X / 2 ^ 103 * W := by
    rw [div_le_iff₀ (by positivity), hW]
    have a : (16.02 / 2 ^ 53 * T + X / 2 ^ 103 * ((1 + T) / C)) * C ^ 2 =
        16.02 / 2 ^ 53 * (T * C * C) + X / 2 ^ 103 * (C * (1 + T)) := by field_simp
    have b := mul_le_mul_of_nonneg_left hWC (by positivity : 0 ≤ X / 2 ^ 103)
    rw [a]; linarith only [hδ, b]
  have h2 : W ≤ 2 ^ 33 * T := by
    rw [hW, div_le_iff₀ hC0]
    -- `(1 + T)·C ≤ 2 ≤ 2^33·T·C·C`, over `C`
    have a : (1 + T) * C ≤ 2 ^ 33 * T * C * C := by linarith only [hS, hC9, hSC]
    exact le_of_mul_le_mul_right a hC0
  have hXW : X * W ≤ 1048576 * W := mul_le_mul_of_nonneg_right hX1 hW0
  have hd1 : d ≤ 24.1 / 2 ^ 53 * T := by linarith only [hd, h1, h2, hXW, hT0]
  have h3 : 1 + T1 ≤ 2 * (1 + T) := by linarith only [hT1, hd1, hT0]
  have h4 : (1 + T1) / C1 ≤ 3 * W := by
    rw [div_le_iff₀ hC10]
    have b := mul_le_mul_of_nonneg_left hC1 hW0
    have c : W * ((1 - 1 / 2 ^ 38) * C) = (1 - 1 / 2 ^ 38) * (1 + T) := by rw [hW]; field_simp
    rw [c] at b
    linarith only [b, h3, hT0]
  linarith only [he, hT1, hd1, h4, h2, hT0]

/-- **The value before the last rounding.** -/
theorem kerT_err (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|)
    (hhi : |F32.val x| < 1048576) : Fin64 (kerT m x) ∧
      |val (kerT m x) - Real.tan (F32.val x)| ≤ (1 / 2 ^ 47 - 1 / 2 ^ 60) * |Real.tan (F32.val x)| ∧
      1 / 2 ^ 32 ≤ |Real.tan (F32.val x)| ∧ |Real.tan (F32.val x)| ≤ 2 ^ 32 := by
  obtain ⟨K, hw, hR, hρ, hRρ⟩ := rdM_err m rdOK_128 hx hlo hhi
  obtain ⟨-, hc32, hsc⟩ := f32_sincos_lower (F32.onGrid_val hx) (by norm_num; exact hlo) (by norm_num; exact hhi)
  unfold kerT
  dsimp only
  generalize rdM m 0x40445f306dc9c883 0x3f80000000000000 x = q at *
  obtain ⟨r, k⟩ := q
  dsimp only at *
  have hp := Real.pi_pos
  have hj128 : k.toNat % 128 < 128 := Nat.mod_lt _ (by norm_num)
  have hi : ((k &&& 127#32) <<< 2).toNat = 4 * (k.toNat % 128) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, show (127#32).toNat = 2 ^ 7 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
    omega
  obtain ⟨t, ht⟩ : ∃ t : ℤ, ((k.toNat % 128 : ℕ) : ℤ) = K - 128 * t := ⟨K / 128, by push_cast; rw [hw]; omega⟩
  generalize k.toNat % 128 = j at hj128 hi ht
  have hjr : (j : ℝ) = K - 128 * t := by exact_mod_cast ht
  set X := F32.val x
  set R := val r
  set ρ := X / Real.pi - K / 128 with hρd
  have hρ' : |ρ| ≤ 1 / 2 ^ 8 + 1 / 70000 := hρ.trans (by norm_num)
  have hRb : |R| ≤ 1 / 2 ^ 8 + 1 / 2 ^ 16 := by
    have a := abs_sub_abs_le_abs_sub R ρ
    linarith only [a, hRρ, hρ', hhi]
  -- the angles: `x` and `x + π(R - ρ)`, and the rows'
  have eX : Real.pi * (X / Real.pi) = X := by field_simp
  obtain ⟨eT0, eC0⟩ := tan_shift (A := j / 128 + ρ) (B := X / Real.pi) (t := t) (by rw [hjr, hρd]; ring)
  obtain ⟨eT1, eC1⟩ := tan_shift (A := j / 128 + R) (B := X / Real.pi + (R - ρ)) (t := t) (by rw [hjr, hρd]; ring)
  rw [mul_add Real.pi (X / Real.pi), eX] at eT1 eC1
  rw [eX] at eT0 eC0
  have hφs := phi_le_sin (by omega : j < 192) (hρ'.trans (by norm_num))
  have hφc := phi_le_sin (by omega : j + 64 < 192) (hρ'.trans (by norm_num))
  rw [sin_row64, eC0] at hφc
  have hc0 : 0 < |Real.cos X| := lt_of_lt_of_le (by positivity) hc32
  have hcn : Real.cos X ≠ 0 := abs_pos.1 hc0
  have hTs : |Real.sin X| = |Real.tan X| * |Real.cos X| := by rw [← abs_mul, Real.tan_mul_cos hcn]
  have hSs : |Real.sin (Real.pi * (j / 128 + ρ))| = |Real.sin X| := by
    have h1 := Real.sin_sq_add_cos_sq (Real.pi * (j / 128 + ρ))
    have h2 := Real.sin_sq_add_cos_sq X
    rw [← sq_abs (Real.cos _), eC0, sq_abs] at h1
    rw [← sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
    linarith only [h1, h2]
  rw [hSs] at hφs
  have hone : 1 ≤ |Real.sin X| + |Real.cos X| := by
    have h2 := Real.sin_sq_add_cos_sq X
    have a := mul_le_of_le_one_right (abs_nonneg (Real.sin X)) (Real.abs_sin_le_one X)
    have b := mul_le_of_le_one_right (abs_nonneg (Real.cos X)) (Real.abs_cos_le_one X)
    rw [← sq, sq_abs] at a b
    linarith only [h2, a, b]
  have hπρ : Real.pi * |ρ| ≤ 4 * (|Real.sin X| * |Real.cos X|) := by
    have s0 := abs_nonneg (Real.sin X)
    have a := mul_le_mul_of_nonneg_right hφs hc0.le
    have b := mul_le_mul_of_nonneg_right hφc s0
    have c := mul_le_mul_of_nonneg_left hone (by positivity : 0 ≤ Real.pi * |ρ|)
    linarith only [a, b, c]
  have hδ : |Real.pi * (R - ρ)| ≤ 16.02 / 2 ^ 53 * (|Real.tan X| * |Real.cos X| * |Real.cos X|) + |X| / 2 ^ 103 := by
    rw [abs_mul, abs_of_pos hp, ← hTs]
    have a := mul_le_mul_of_nonneg_left hRρ hp.le
    have b := mul_le_mul_of_nonneg_right Real.pi_le_four (by positivity : 0 ≤ |X| / 2 ^ 105)
    linarith only [a, b, hπρ, mul_nonneg (abs_nonneg (Real.sin X)) hc0.le]
  have hsm : |X + Real.pi * (R - ρ) - X| ≤ 1 / 2 ^ 38 * |Real.cos X| := by
    rw [add_sub_cancel_left]
    refine hδ.trans ?_
    rw [← hTs]
    have a := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one X) hc0.le
    linarith only [a, hhi, hc32]
  obtain ⟨m1, m2⟩ := tan_move hcn hsm
  rw [add_sub_cancel_left] at m2
  have hT0 := abs_nonneg (Real.tan X)
  have hWC : 1 ≤ |Real.cos X| * (1 + |Real.tan X|) := by rw [hTs] at hone; linarith only [hone]
  have hT32 : |Real.tan X| ≤ 2 ^ 32 := by
    have a := mul_le_mul_of_nonneg_left hc32 hT0
    rw [← hTs] at a
    linarith only [a, Real.abs_sin_le_one X]
  have t1 := abs_sub_abs_le_abs_sub (Real.tan (X + Real.pi * (R - ρ))) (Real.tan X)
  have hT1 : |Real.tan (X + Real.pi * (R - ρ))| ≤ 2 ^ 62 := by
    have a : |Real.pi * (R - ρ)| / |Real.cos X| ^ 2 ≤ 2 ^ 38 := by
      rw [div_le_iff₀ (by positivity)]
      rw [add_sub_cancel_left] at hsm
      have c : 1 / 2 ^ 38 * |Real.cos X| ≤ 2 ^ 38 * |Real.cos X| ^ 2 := by
        have := mul_le_mul_of_nonneg_right hc32 hc0.le
        rw [sq]; linarith only [this, hc0]
      exact hsm.trans c
    linarith only [t1, m2, a, hT32]
  obtain ⟨kf, ke⟩ := ktanM_err m hi hj128 hR hRb rfl rfl
    (by rw [eC1]; linarith only [m1, hc32]) (by rw [eT1]; exact hT1)
  rw [eT1, eC1] at ke
  have hb := budget hc32 (Real.abs_cos_le_one X) hT0 (by rw [← hTs]; exact Real.abs_sin_le_one X)
    (by rw [← hTs]; exact hsc) rfl hWC (abs_nonneg X) hhi.le hδ m1 m2 (by linarith only [t1]) ke
  refine ⟨kf, (abs_sub_le _ _ _).trans hb, ?_, hT32⟩
  rw [hTs] at hsc
  have a := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one X) (mul_nonneg hT0 hc0.le)
  have b := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one X) hT0
  linarith only [hsc, a, b]

/-! ## Correct rounding -/

/-- A value within `(2^-47 - 2^-60)·|tan x|` of `tan x` rounds as `tan x`, unless the axiom lists the input. -/
theorem cell_isRound {near : List (ℕ × ℕ)} (hax : TcpCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : 1 / 4096 ≤ |F32.val x|) {y : Binary64} (fy : Fin64 y)
    (he : |val y - Real.tan (F32.val x)| ≤ (1 / 2 ^ 47 - 1 / 2 ^ 60) * |Real.tan (F32.val x)|)
    (h0 : 1 / 2 ^ 32 ≤ |Real.tan (F32.val x)|) (hf1 : |Real.tan (F32.val x)| ≤ 2 ^ 32)
    (hl : near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) = none) :
    F32.IsRound m (Real.tan (F32.val x)) (rndM m y) := by
  have hF := hax _ (F32.abs_fin hx) (by rw [F32.val_abs hx]; linarith only [hlo])
  rw [show ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = ExecFloat.Binary.toNatBits x % 2 ^ 31 by
    rw [F32.toNatBits_abs, F32.ax_toNat], F32.val_abs hx, tan_abs_abs, hl] at hF
  generalize Real.tan (F32.val x) = f at *
  have hf0 : 0 < |f| := lt_of_lt_of_le (by norm_num) h0
  obtain ⟨b1, b2⟩ := abs_le.1 he
  have hs : (val y < 0 ↔ f < 0) ∧ val y ≠ 0 := by
    rcases lt_or_gt_of_ne (abs_pos.1 hf0) with hn | hp
    · rw [abs_of_neg hn] at b2
      have : val y < 0 := by linarith only [b2, hn]
      exact ⟨⟨fun _ => hn, fun _ => this⟩, this.ne⟩
    · rw [abs_of_pos hp] at b1
      have : 0 < val y := by linarith only [b1, hp]
      exact ⟨⟨fun h => absurd h (not_lt.2 this.le), fun h => absurd h (not_lt.2 hp.le)⟩, this.ne'⟩
  have a1 := abs_sub_abs_le_abs_sub (val y) f
  have a2 := abs_sub_abs_le_abs_sub f (val y)
  rw [abs_sub_comm] at a2
  have hmax : (2 : ℝ) ^ 33 ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  obtain ⟨n, f1, f2⟩ := hF
  exact F32.isRound_of_cell_signed m n fy hs.2 hs.1 (by linarith only [a1, he, hf1, hmax, hf0])
    (by linarith only [f1, a2, he, hf0]) (by linarith only [f2, a1, he, hf0]) (by linarith only [f1, hf0])
    (by linarith only [f2, hf0])

/-- The one `|x|` of the range that the kernel gets wrong (rounding up, at `-x`) and that is no exception of CellPoly. -/
def tanW0 : ℕ := 0x3f8a1f62

/-- At the word `w` the kernel rounds in the mode `m` as that of the CellPoly program. -/
noncomputable def dirSame (m : Mode) (W : TcpWords) (w : ℕ) : Bool :=
  ExecFloat.Binary.toNatBits (rndM m (kerT m (ExecFloat.Binary.ofNatBits w))) ==
    ExecFloat.Binary.toNatBits (rndM m (tcpKerM m W (ExecFloat.Binary.ofNatBits w)))

/-- `dirSame` at every listed input of the range but `W0` and the exceptions, and at its negative. -/
noncomputable def dirNearOK (m : Mode) (W : TcpWords) (W0 : ℕ) (E near : List (ℕ × ℕ)) : Bool :=
  near.all fun p => decide (0x49800000 ≤ p.1) || p.1 == W0 || scpHasExc E p.1 ||
    (dirSame m W p.1 && dirSame m W (p.1 + 2 ^ 31))

theorem dirNearOK_append {m : Mode} {W : TcpWords} {W0 : ℕ} {E a b : List (ℕ × ℕ)} (ha : dirNearOK m W W0 E a = true)
    (hb : dirNearOK m W W0 E b = true) : dirNearOK m W W0 E (a ++ b) = true := by
  unfold dirNearOK at *; rw [List.all_append, ha, hb]; rfl

/-- **The range of the kernel**, in any mode. -/
theorem dir_isRound {W : TcpWords} {E : List (ℕ × ℕ)} {H : ExHash} {near : List (ℕ × ℕ)} {cq pc : List ℚ}
    {a : TcpAcc} {b : ℚ} {rest : List ℚ} (h : TcpOK W E H near cq pc a b rest) (hax : TcpCell near) (m : Mode)
    {W0 : ℕ} (hN : dirNearOK m W W0 E near = true) {x : Binary32}
    (hin : dirIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))
    (hne : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 ≠ BitVec.ofNat 32 W0) :
    F32.IsRound m (Real.tan (F32.val x))
      (tcpExc m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (kerT m x))) := by
  obtain ⟨hx, hs, hs2, hlo, hhi⟩ := dirIn_spec hin
  have hold := tcp_main h hax m hx hs
  have hax' : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31) := by
    apply BitVec.eq_of_toNat_eq
    rw [F32.ax_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := _ % 2 ^ 31) (hs2.trans (by norm_num))]
  rw [hax'] at hold hne ⊢
  unfold tcpExc at hold ⊢
  cases hlk : cpLook E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)) with
  | some z => rw [hlk] at hold; exact hold
  | none =>
    rw [hlk] at hold
    dsimp only at hold ⊢
    cases hl : near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) with
    | none =>
      obtain ⟨fy, err, h0, h1⟩ := kerT_err m hx hlo hhi
      exact cell_isRound hax m hx hlo fy err h0 h1 hl
    | some n =>
      have hm := List.all_eq_true.1 hN _ (F32.lookup_mem hl)
      have hexc : scpHasExc E (ExecFloat.Binary.toNatBits x % 2 ^ 31) = false := by
        unfold scpHasExc
        rw [List.any_eq_false]
        intro p hp e
        rw [beq_iff_eq] at e
        exact cpLook_none hlk p hp (by rw [e])
      have hW : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ W0 := fun e => hne (by rw [e])
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_le.2 hs2, hW, hexc,
        Bool.false_eq_true, false_or] at hm
      have hx' : dirSame m W (ExecFloat.Binary.toNatBits x) = true := by
        rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with hl | hl
        · rw [Nat.mod_eq_of_lt hl] at hm; exact hm.1
        · have hw := F32.bits32_lt x
          rw [show ExecFloat.Binary.toNatBits x % 2 ^ 31 + 2 ^ 31 = ExecFloat.Binary.toNatBits x by omega] at hm
          exact hm.2
      rw [dirSame, beq_iff_eq, ExecFloat.Binary.ofNatBits_toNatBits] at hx'
      have e := congrArg (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) hx'
      simp only [ExecFloat.Binary.ofNatBits_toNatBits] at e
      rw [e]; exact hold

/-- **`tanf`** in the mode `m`. -/
theorem dirF_tan {W : TcpWords} {E : List (ℕ × ℕ)} {H : ExHash} {near : List (ℕ × ℕ)} {cq pc : List ℚ}
    {a : TcpAcc} {b : ℚ} {rest : List ℚ} (h : TcpOK W E H near cq pc a b rest) (hax : TcpCell near) (m : Mode)
    {W0 : ℕ} (hN : dirNearOK m W W0 E near = true) {g : Binary32 → Binary32} (hg : TanSpec32RM m g) :
    TanSpec32RM m (dirF m (BitVec.ofNat 32 W0) E g) := by
  refine ⟨fun x hx h0 => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩ <;> unfold dirF <;> dsimp only <;> split_ifs with h1 h2
  · exact hg.1 x hx h0
  · exact dir_isRound h hax m hN h1 h2
  · exact hg.1 x hx h0
  · exact hg.2.1 x hx
  · exact absurd (dirIn_spec h1).1 hx
  · exact hg.2.1 x hx
  · exact hg.2.2 x hx h0
  · have := (dirIn_spec h1).2.2.2.1; rw [h0, abs_zero] at this; norm_num at this
  · exact hg.2.2 x hx h0

end Mathri.Tan.Row
