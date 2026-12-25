/-
The correctly rounded binary32 `cos`, from the program and the proof of the correctly rounded `sin`
(`Mathri.Sin.F32.CR.Fn`, `Mathri.Sin.F32.CR.Spec`): the reduction `x·128/π = K + t` gives `x + π/2` the
reduction `(K + 64) + t`, so the kernel at the table entry `K + 64` computes `sin(x + π/2) = cos x`
with the bound of `crKer_spec` (`crKer_cos`).

    ux = bits(x); ax = ux & 0x7fffffff
    ax not finite       → NaN
    |x| < 2^-12         → 1                        (`roundAt_cos_tiny`)
    ax listed in `ex`   → the listed word
    |x| < 2^20          → rnd(kernel(t, K + 64)) of the fast reduction of x
    otherwise           → rnd(kernel(t, K + 64)) of the 128-bit Payne–Hanek reduction of |x|

`cos` is even: no sign anywhere, and the axiom (`Mathri.TMD.cosf_tmd`) at `|x|` serves `x`.
-/
module

public import Mathri.Sin.F32.CR.Spec
public import Mathri.Cos.F32.CR.TMD
public import Mathri.Cos.Spec
import Mathri.F32.Decode
import Mathri.F32.Hard

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (grid_eq_of_close)
open Mathri.F32 (toNat_xor_sign)
open Mathri.F32 (lookup_mem)
open Mathri.F32 (word_abs_toNat)

/-! ## The Lean model -/

/-- The two reductions and the kernel at the entry `K + 64`. -/
def crCosMainF (W : CRWords) (x : Binary32) (ux : BitVec 32) : Binary32 :=
  if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32) then
    rndF (crKerF W (crRedF x).1
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (crRedF x).2)).setWidth 32 + 64#32))
  else
    rndF (crKerF W (crPHF W.T0 W.T1 W.T2 W.T3 ux).1 ((crPHF W.T0 W.T1 W.T2 W.T3 ux).2 + 64#32))

/-- The exceptions `(|x|, RN(cos |x|))`, in front of `d`. -/
def crCosExF : List (BitVec 32 × BitVec 32) → BitVec 32 → Binary32 → Binary32
  | [], _, d => d
  | (w, y) :: l, ax, d =>
    if ax = w then ExecFloat.Binary.ofNatBits y.toNat
    else crCosExF l ax d

private theorem crCosExF_look (l : List (BitVec 32 × BitVec 32)) (ax : BitVec 32) (d : Binary32) :
    crCosExF l ax d = match exLook l ax with
      | some y => ExecFloat.Binary.ofNatBits y.toNat
      | none => d := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨w, y⟩ := p
    by_cases h : ax = w <;> simp [crCosExF, exLook, h, ih]

/-- The whole function. -/
def crCosF (W : CRWords) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32) then
      ExecFloat.Binary.ofNatBits 0x3f800000
    else
      crCosExF W.ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
        (crCosMainF W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- The fast path, in the context `[ax, ux, x]`: `crFastIR` with the index plus 64. -/
def crCosFastIR (W : CRWords) : Exp [.u32, .u32, .f32] .f32 :=
  .note (.rem "|x| < 2^20: x*128/pi = K + t with K an integer. kf = x*128/pi + shifter holds") <|
  .note (.rem "K in its low bits; t uses 128/pi in two parts.") <|
  .let_ "X" (.ext (v# 2))
  (.let_ "kf" (.add64 (.mul64 (v# 0) (.f64 wMK)) (.f64 wC))
  (.let_ "t" (.add64 (.sub64 (.mul64 (v# 1) (.f64 wMHI)) (.sub64 (v# 0) (.f64 wC)))
    (.mul64 (v# 1) (.f64 wMLO)))
  (.note (.rem "cos x = sin(x + pi/2): the sine kernel at the table entry K + 64.") <|
   .let_ "i" (.iadd (.trunc (.bits64 (v# 1))) (.word 64#32))
    (.rnd (crKerIR W)))))

/-- The 128-bit Payne–Hanek path, in the context `[ax, ux, x]`: `crSlowIR` with the index plus 64
and no sign. -/
def crCosSlowIR (W : CRWords) : Exp [.u32, .u32, .f32] .f32 :=
  .note (.rem "Payne-Hanek reduction of |x| = m*2^(b - 150): multiply m by the 128 bits of") <|
  .note (.rem "the table row for b that matter modulo 256 steps.") <|
  .let_ "m" (.zext (.iadd (.and (v# 1) (.word 0x7fffff#32)) (.word 0x800000#32)))
  (.let_ "b" (.and (.shr (v# 2) 23) (.word 0xff#32))
  (.note (.rem "The product in 32-bit limbs, lowest first, propagating the carries.") <|
   .let_ "p3" (.imul (v# 1) (.table "" W.T3 (v# 0)))
  (.let_ "p2" (.iadd (.imul (v# 2) (.table "" W.T2 (v# 1)))
    (.shr (v# 0) 32))
  (.let_ "p1" (.iadd (.imul (v# 3) (.table "" W.T1 (v# 2)))
    (.shr (v# 0) 32))
  (.let_ "p0" (.iadd (.imul (v# 4)
      (.table "" W.T0 (v# 3)))
    (.shr (v# 0) 32))
  (.let_ "fhi" (.iadd (.shl (v# 0) 32) (.and (v# 1) (.word 0xffffffff#64)))
  (.let_ "flo" (.iadd (.shl (.and (v# 3) (.word 0xffffffff#64)) 32)
    (.and (v# 4) (.word 0xffffffff#64)))
  (.note (.rem "\nTop 8 bits of the rounded product: K. The rest, signed, is the fraction t.") <|
   .let_ "r" (.iadd (v# 1) (.word 0x80000000000000#64))
  (.let_ "rem" (.isub (.and (v# 0) (.word 0xffffffffffffff#64)) (.word 0x80000000000000#64))
  (.let_ "lb" (.and (v# 3) (.word 0xff#64))
  (.let_ "t" (.add64
      (.mul64 (.cvt64 (.isub (v# 1) (v# 0))) (.f64 w2m56))
      (.mul64 (.cvt64 (.iadd (.shl (v# 0) 45) (.shr (v# 3) 19)))
        (.f64 w2m101)))
  (.note (.rem "cos x = sin(x + pi/2): the sine kernel at the table entry K + 64.") <|
   .let_ "i" (.iadd (.trunc (.shr (v# 3) 56)) (.word 64#32))
    (.rnd (crKerIR W))))))))))))))

/-- The exceptions one after another in front of `d`, in the context `[ax, ux, x]`. -/
def crCosExChainIR : List (BitVec 32 × BitVec 32) → Exp [.u32, .u32, .f32] .f32 →
    Exp [.u32, .u32, .f32] .f32
  | [], d => d
  | (w, y) :: l, d => .ite (.eq (v# 0) (.word w)) (.ofBits (.word y)) (crCosExChainIR l d)

/-- The exceptions in front of `d`, in the context `[ax, ux, x]`: by the hash `H` where it serves
(`ExHash.use`). -/
def crCosExIR (l : List (BitVec 32 × BitVec 32)) (H : ExHash) (d : Exp [.u32, .u32, .f32] .f32) :
    Exp [.u32, .u32, .f32] .f32 :=
  if H.use l then exHashIR H l Var.zero (.ofBits (v# 0)) d else crCosExChainIR l d

/-- The whole program. -/
def crCosIR (W : CRWords) : Exp [.f32] .f32 :=
  .note (.rem "Correctly rounded cos x, on |x| since cos is even.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.note (.rem "|x| < 2^-12: cos x rounds to 1. A few hard inputs are listed; the others") <|
       .note (.rem "use the fast reduction below 2^20, Payne-Hanek from there.") <|
       .ite (.lt (.abs (v# 2)) (.f32 0x39800000)) (.f32 0x3f800000)
        (crCosExIR W.ex .empty (.ite (.lt (.abs (v# 2)) (.f32 0x49800000))
          (crCosFastIR W) (crCosSlowIR W))))
      (.note (.rem "Infinity or NaN.") <|
       .flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))

theorem crCosExIR_eval (pool : Nat → Binary32) (l : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (d : Exp [.u32, .u32, .f32] .f32) (ax ux : BitVec 32) (x : Binary32) :
    (crCosExIR l H d).evalP pool (.cons ax (.cons ux (.cons x .nil))) =
      crCosExF l ax (d.evalP pool (.cons ax (.cons ux (.cons x .nil)))) := by
  unfold crCosExIR
  split
  · rename_i h
    rw [exHashIR_evalP pool (ExHash.use_ok h), crCosExF_look]
    simp only [Env.get]
    cases exLook l ax <;> rfl
  · rename_i h
    clear h
    induction l with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨w, y⟩ := p
      simp only [crCosExChainIR, crCosExF, Exp.evalP, Env.get, decide_eq_true_eq, ih]

private theorem crCosFastIR_eval (W : CRWords) (ax ux : BitVec 32) (x : Binary32) :
    (crCosFastIR W).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons ux (.cons x .nil))) =
      rndF (crKerF W (crRedF x).1
        ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (crRedF x).2)).setWidth 32 + 64#32)) := by
  simp only [crCosFastIR, Exp.evalP, Env.get, crKerIR_eval]
  rfl

private theorem crCosSlowIR_eval (W : CRWords) (ax ux : BitVec 32) (x : Binary32) :
    (crCosSlowIR W).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons ux (.cons x .nil))) =
      rndF (crKerF W (crPHF W.T0 W.T1 W.T2 W.T3 ux).1 ((crPHF W.T0 W.T1 W.T2 W.T3 ux).2 + 64#32)) := by
  simp only [crCosSlowIR, Exp.evalP, Env.get, crKerIR_eval]
  rfl

/-- The function an instance names. -/
def crCosFn (W : CRWords) (name : String) : Fn1 := ⟨name, crCosIR W⟩

theorem crCosFn_run (W : CRWords) (name : String) (x : Binary32) :
    (crCosFn W name).run x = crCosF W x := by
  unfold crCosFn Fn1.run Exp.eval crCosIR
  simp only [Exp.evalP, Env.get, crCosExIR_eval, decide_eq_true_eq, crCosFastIR_eval,
    crCosSlowIR_eval]
  unfold crCosF crCosMainF
  rfl

/-! ## Correctness -/

/-- The program on the hard cases, both signs: `RN(cos x)` for `x` and `-x`. -/
def crCosHardOK (W : CRWords) (hard : List (ℕ × ℕ)) : Bool :=
  hard.all fun p =>
    ExecFloat.Binary.isFinite (ExecFloat.Binary.ofNatBits p.2 : Binary32) &&
    ExecFloat.Binary.toNatBits (crCosF W (ExecFloat.Binary.ofNatBits p.1)) == p.2 &&
    ExecFloat.Binary.toNatBits (crCosF W (-(ExecFloat.Binary.ofNatBits p.1 : Binary32))) == p.2

/-- `roundAt (cos x) = 1` for `|x| < 2^-12`: `1` is a grid point within `x²/2 < 2^-25` of `cos x`. -/
theorem roundAt_cos_tiny {x : ℝ} (hx : |x| < 1 / 4096) :
    Model.roundAt F32.fmt (Real.cos x) = 1 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
  have h2 := Real.cos_le_one x
  have hx2 : x ^ 2 < 1 / 2 ^ 24 := by
    rw [← sq_abs]
    calc |x| ^ 2 < (1 / 4096) ^ 2 := pow_lt_pow_left₀ hx (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 24 := by norm_num
  have hg1 : F32.OnGrid (1 : ℝ) := by simpa using F32.onGrid_of_int 1 0 (by norm_num) (by norm_num)
  have hr := F32.round_nearest hg1 (Real.cos x)
  have hc : |1 - Real.cos x| < 1 / 2 ^ 25 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hd : |Model.roundAt F32.fmt (Real.cos x) - 1| < 1 / 2 ^ 24 := by
    have := abs_sub_le (Model.roundAt F32.fmt (Real.cos x)) (Real.cos x) 1
    rw [abs_sub_comm (Real.cos x) 1] at this
    linarith
  apply grid_eq_of_close (F32.onGrid_roundAt _) hg1 (-1)
  · have := (abs_lt.1 hd).1
    rw [abs_of_pos (by linarith)]; norm_num; linarith
  · norm_num
  · norm_num; linarith

/-- The table index of `K + 64`. -/
theorem idx64 {i : BitVec 32} {K : ℤ} (h : i.toNat % 256 = (K % 256).toNat) :
    (i + 64#32).toNat % 256 = ((K + 64) % 256).toNat := by
  rw [BitVec.toNat_add, show (64#32).toNat = 64 from rfl]
  have := i.isLt
  omega

/-- **The kernel at the entry `K + 64` is a `cos`**, with the bound of `crKer_spec`. -/
theorem crKer_cos {P : CRTab} {W : CRWords} {hard : List (ℕ × ℕ)} (hP : P.ok = true)
    (hW : W.ok P hard = true)
    (hencl : ∀ j < 65, ((P.sLo.getD j 0 : ℚ) : ℝ) ≤ Real.sin (j * Real.pi / 128) ∧
      Real.sin (j * Real.pi / 128) ≤ ((P.sHi.getD j 0 : ℚ) : ℝ))
    (hoc : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
      |((P.c0 : ℚ) : ℝ) - 1 + S * (P.c0 * W.qD0 + (Real.pi / 128) ^ 2 / 2) +
        S ^ 2 * (P.c0 * W.qD1 - (Real.pi / 128) ^ 4 / 24) + S ^ 3 * ((Real.pi / 128) ^ 6 / 720)| +
          1 / 2 ^ 65 ≤ P.εc * (1 - (Real.pi / 128) ^ 2 * S / 2))
    (hos : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
      |((P.s0 : ℚ) : ℝ) - 1 + S * (P.s0 * W.qS0 + (Real.pi / 128) ^ 2 / 6) +
        S ^ 2 * (P.s0 * W.qS1 - (Real.pi / 128) ^ 4 / 120) + S ^ 3 * ((Real.pi / 128) ^ 6 / 5040)| +
          1 / 2 ^ 68 ≤ P.εs * (1 - (Real.pi / 128) ^ 2 * S / 6))
    {x : ℝ} {K : ℤ} {i : BitVec 32} (hi : i.toNat % 256 = (K % 256).toNat) {t : Binary64}
    (ht : Fin64 t) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2 ^ 40)
    (hT : |x * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 20)
    (htT : |val t - (x * (128 / Real.pi) - K)| ≤ u * |x * (128 / Real.pi) - K| + δ) :
    Fin64 (crKerF W t (i + 64#32)) ∧
      |val (crKerF W t (i + 64#32)) - Real.cos x| ≤
        25 / 2 ^ 54 * |Real.cos x| + 3 * (Real.pi / 128 * δ) + 1 / 2 ^ 190 := by
  have e : (x + Real.pi / 2) * (128 / Real.pi) - ((K + 64 : ℤ) : ℝ) = x * (128 / Real.pi) - K := by
    have := Real.pi_pos.ne'
    push_cast; field_simp; ring
  have h := crKer_spec hP hW hencl hoc hos (x := x + Real.pi / 2) (K := K + 64) (idx64 hi) ht hδ0
    hδ (by rw [e]; exact hT) (by rw [e]; exact htT)
  rwa [Real.sin_add_pi_div_two] at h

private theorem cosfB_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Mathri.TMD.cosfB x := by
  unfold Mathri.TMD.cosfB; split_ifs <;> positivity

/-- The two reductions, the kernel and the rounding, on an input that is not hard. -/
theorem crCosMain_spec {P : CRTab} {W : CRWords} {hard : List (ℕ × ℕ)} (hP : P.ok = true)
    (hW : W.ok P hard = true)
    (hencl : ∀ j < 65, ((P.sLo.getD j 0 : ℚ) : ℝ) ≤ Real.sin (j * Real.pi / 128) ∧
      Real.sin (j * Real.pi / 128) ≤ ((P.sHi.getD j 0 : ℚ) : ℝ))
    (hoc : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
      |((P.c0 : ℚ) : ℝ) - 1 + S * (P.c0 * W.qD0 + (Real.pi / 128) ^ 2 / 2) +
        S ^ 2 * (P.c0 * W.qD1 - (Real.pi / 128) ^ 4 / 24) + S ^ 3 * ((Real.pi / 128) ^ 6 / 720)| +
          1 / 2 ^ 65 ≤ P.εc * (1 - (Real.pi / 128) ^ 2 * S / 2))
    (hos : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
      |((P.s0 : ℚ) : ℝ) - 1 + S * (P.s0 * W.qS0 + (Real.pi / 128) ^ 2 / 6) +
        S ^ 2 * (P.s0 * W.qS1 - (Real.pi / 128) ^ 4 / 120) + S ^ 3 * ((Real.pi / 128) ^ 6 / 5040)| +
          1 / 2 ^ 68 ≤ P.εs * (1 - (Real.pi / 128) ^ 2 * S / 6))
    (x : Binary32) (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|)
    (htmd : Model.roundAt F32.fmt (Real.cos |F32.val x| - Mathri.TMD.cosfB |F32.val x|) =
      Model.roundAt F32.fmt (Real.cos |F32.val x| + Mathri.TMD.cosfB |F32.val x|)) :
    F32.Fin32 (crCosMainF W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
      F32.val (crCosMainF W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) =
        Model.roundAt F32.fmt (Real.cos (F32.val x)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, l0, l1, l2, l3, -, hrows, -, -⟩ :=
    crWords_spec hW
  obtain ⟨h20f, h20v⟩ := Mathri.F32.of_decodes (w := 0x49800000) (q := 2 ^ 20) (by decide +kernel)
  have hp := Real.pi_pos
  have hB0 := cosfB_nonneg (abs_nonneg (F32.val x))
  have hC1 := Real.abs_cos_le_one |F32.val x|
  rw [← Real.cos_abs]
  unfold crCosMainF
  by_cases hf : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32)
  · -- the fast path, on `x`
    simp only [hf, ite_true]
    have hxs : |F32.val x| < 2 ^ 20 := by
      have := (F32.lt_iff (F32.abs_fin hx) h20f).1 hf
      rw [F32.val_abs hx, h20v] at this; push_cast at this; exact this
    obtain ⟨K, hidx, hfin, hT, htT⟩ := crRed_spec hx hlo hxs
    have hi : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (crRedF x).2)).setWidth 32).toNat % 256 =
        (K % 256).toNat := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have h1 : ExecFloat.Binary.toNatBits (crRedF x).2 % 2 ^ 64 % 2 ^ 32 % 256 =
          ExecFloat.Binary.toNatBits (crRedF x).2 % 256 := by omega
      rw [h1]; omega
    have hδ : 1 / 2 ^ 77 * |F32.val x| ≤ 1 / 2 ^ 40 := by
      have : 1 / 2 ^ 77 * |F32.val x| ≤ 1 / 2 ^ 77 * 2 ^ 20 :=
        mul_le_mul_of_nonneg_left hxs.le (by positivity)
      linarith [show (1 : ℝ) / 2 ^ 77 * 2 ^ 20 ≤ 1 / 2 ^ 40 by norm_num]
    obtain ⟨hkf, hkb⟩ := crKer_cos hP hW hencl hoc hos (x := F32.val x) hi hfin (by positivity) hδ
      hT htT
    have hB : Mathri.TMD.cosfB |F32.val x| = 25 / 2 ^ 54 * |Real.cos (|F32.val x|)| +
        |F32.val x| / 2 ^ 80 := by
      unfold Mathri.TMD.cosfB; simp only [hxs, ↓reduceIte]
    rw [← Real.cos_abs] at hkb
    refine crRnd_spec (a := Real.cos |F32.val x|) (B := Mathri.TMD.cosfB |F32.val x|) hkf hC1 hB0
      ?_ ?_ htmd
    · rw [hB]
      have : |F32.val x| / 2 ^ 80 ≤ 2 ^ 20 / 2 ^ 80 := by gcongr
      have : (2 : ℝ) ^ 20 / 2 ^ 80 ≤ 1 / 2 := by norm_num
      nlinarith
    · refine hkb.trans ?_
      rw [hB]
      have : 3 * (Real.pi / 128 * (1 / 2 ^ 77 * |F32.val x|)) + 1 / 2 ^ 190 ≤ |F32.val x| / 2 ^ 80 := by
        have : (1 : ℝ) / 2 ^ 190 ≤ (1 / 4096) / 2 ^ 82 := by norm_num
        have : (1 / 4096) / 2 ^ 82 ≤ |F32.val x| / 2 ^ 82 := by gcongr
        nlinarith [Real.pi_lt_d2]
      linarith
  · -- the Payne–Hanek path, on `|x|`
    simp only [hf, ite_false]
    have hbig : 2 ^ 20 ≤ |F32.val x| := by
      have := not_lt.1 (fun h => hf ((F32.lt_iff (F32.abs_fin hx) h20f).2 h))
      rw [F32.val_abs hx, h20v] at this; push_cast at this; exact this
    obtain ⟨K, hidx, hfin, hT, htT⟩ := crPH_spec Mathri.Real.piLo270_lt Mathri.Real.lt_piHi270 l0 l1 l2
      l3 hrows x hx hbig
    set ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
    have hi : (crPHF W.T0 W.T1 W.T2 W.T3 ux).2.toNat % 256 = (K % 256).toNat := by
      have h0 := Int.emod_nonneg K (by norm_num : (256 : ℤ) ≠ 0)
      have h1 := Int.emod_lt_of_pos K (by norm_num : (0 : ℤ) < 256)
      omega
    obtain ⟨hkf, hkb⟩ := crKer_cos hP hW hencl hoc hos (x := |F32.val x|) hi hfin (by positivity)
      (by norm_num) (hT.trans (by norm_num)) htT
    have hB : Mathri.TMD.cosfB |F32.val x| = 25 / 2 ^ 54 * |Real.cos (|F32.val x|)| + 1 / 2 ^ 90 := by
      unfold Mathri.TMD.cosfB; simp only [not_lt.2 hbig, ↓reduceIte]
    exact crRnd_spec (a := Real.cos |F32.val x|) (B := Mathri.TMD.cosfB |F32.val x|) hkf hC1 hB0
      (by rw [hB]; nlinarith [abs_nonneg (Real.cos |F32.val x|)])
      (hkb.trans (by
        rw [hB]
        have : 3 * (Real.pi / 128 * (1 / 2 ^ 95)) + 1 / 2 ^ 190 ≤ (1 : ℝ) / 2 ^ 90 := by
          nlinarith [Real.pi_lt_d2]
        linarith)) htmd

private theorem crCosExF_skip (l : List (BitVec 32 × BitVec 32)) (ax : BitVec 32) (d : Binary32)
    (h : ∀ p ∈ l, p.1 ≠ ax) : crCosExF l ax d = d := by
  rw [crCosExF_look, exLook_none h]

/-- **The program is the correctly rounded `cos`**, under the TMD axiom for a list of hard cases on
which it is checked. -/
theorem crCosFn_spec (P : CRTab) (W : CRWords) (name : String) {hard : List (ℕ × ℕ)}
    (hP : P.ok = true) (hW : W.ok P hard = true)
    (hencl : ∀ j < 65, ((P.sLo.getD j 0 : ℚ) : ℝ) ≤ Real.sin (j * Real.pi / 128) ∧
      Real.sin (j * Real.pi / 128) ≤ ((P.sHi.getD j 0 : ℚ) : ℝ))
    (hoc : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
      |((P.c0 : ℚ) : ℝ) - 1 + S * (P.c0 * W.qD0 + (Real.pi / 128) ^ 2 / 2) +
        S ^ 2 * (P.c0 * W.qD1 - (Real.pi / 128) ^ 4 / 24) + S ^ 3 * ((Real.pi / 128) ^ 6 / 720)| +
          1 / 2 ^ 65 ≤ P.εc * (1 - (Real.pi / 128) ^ 2 * S / 2))
    (hos : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
      |((P.s0 : ℚ) : ℝ) - 1 + S * (P.s0 * W.qS0 + (Real.pi / 128) ^ 2 / 6) +
        S ^ 2 * (P.s0 * W.qS1 - (Real.pi / 128) ^ 4 / 120) + S ^ 3 * ((Real.pi / 128) ^ 6 / 5040)| +
          1 / 2 ^ 68 ≤ P.εs * (1 - (Real.pi / 128) ^ 2 * S / 6))
    (htmd : Mathri.TMD.CosfTMD hard) (hhard : crCosHardOK W hard = true) :
    CosSpecCR (crCosFn W name).run := by
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  obtain ⟨htf, htv⟩ := Mathri.F32.of_decodes (w := 0x39800000) (q := 1 / 4096) (by decide +kernel)
  obtain ⟨h1f, h1v⟩ := Mathri.F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  have hfinlt : ∀ x : Binary32, F32.Fin32 x → ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by
    intro x hx
    have hfw := (F32.fin_iff_word x).1 hx
    have := hw x; omega
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [crCosFn_run]
    by_cases ht : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32)
    · -- tiny inputs
      unfold crCosF
      rw [word_abs_toNat _ (hw x), hinf]
      simp only [hfinlt x hx, ht, ite_true]
      refine ⟨h1f, ?_⟩
      have : |F32.val x| < 1 / 4096 := by
        have := (F32.lt_iff (F32.abs_fin hx) htf).1 ht
        rw [F32.val_abs hx, htv] at this; push_cast at this; exact this
      rw [roundAt_cos_tiny this, h1v]; norm_num
    have hlo : 1 / 4096 ≤ |F32.val x| := by
      by_contra hc
      push Not at hc
      apply ht
      rw [F32.lt_iff (F32.abs_fin hx) htf, F32.val_abs hx, htv]; push_cast; exact hc
    obtain ⟨xa, hxa⟩ : ∃ xa, xa = ExecFloat.Binary.abs x := ⟨_, rfl⟩
    have fa : F32.Fin32 xa := hxa ▸ F32.abs_fin hx
    have va : F32.val xa = |F32.val x| := hxa ▸ F32.val_abs hx
    have hwa : ExecFloat.Binary.toNatBits xa = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
      hxa ▸ F32.toNatBits_abs32 x
    have h := htmd xa fa (by rw [va]; exact hlo)
    cases hl : hard.lookup (ExecFloat.Binary.toNatBits xa) with
    | none =>
      rw [hl] at h
      unfold crCosF
      rw [word_abs_toNat _ (hw x), hinf]
      simp only [hfinlt x hx, ↓reduceIte]
      simp only [ht, ↓reduceIte]
      rw [crCosExF_skip]
      · rw [va] at h
        exact crCosMain_spec hP hW hencl hoc hos x hx hlo h
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hex, -⟩ := crWords_spec hW
        intro p hp he
        have := hex p hp
        rw [he, word_abs_toNat _ (hw x), ← hwa, hl] at this
        simp at this
    | some y =>
      rw [hl] at h
      have hm := List.all_eq_true.1 hhard _ (lookup_mem hl)
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨⟨hyf, hpos⟩, hneg⟩ := hm
      have hw31 : ExecFloat.Binary.toNatBits xa < 2 ^ 31 := by rw [hwa]; exact Nat.mod_lt _ (by norm_num)
      have hxa' : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits xa) : Binary32) = xa :=
        ExecFloat.Binary.ofNatBits_toNatBits xa
      -- `cos x = cos |x|`, and the program gives `y` on `|x|` and on `-|x|`
      have hcos : Real.cos (F32.val x) = Real.cos (F32.val xa) := by rw [va, Real.cos_abs]
      rw [hcos, h]
      by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
      · have hxx : xa = x := by
          rw [← ExecFloat.Binary.ofNatBits_toNatBits xa, ← ExecFloat.Binary.ofNatBits_toNatBits x, hwa,
            Nat.mod_eq_of_lt hs]
        rw [hxa', hxx] at hpos
        have e : crCosF W x = ExecFloat.Binary.ofNatBits y := by
          rw [← hpos, ExecFloat.Binary.ofNatBits_toNatBits]
        rw [e]; exact ⟨hyf, rfl⟩
      · have hxw : ExecFloat.Binary.toNatBits x = ExecFloat.Binary.toNatBits xa + 2 ^ 31 := by
          have := hw x; rw [hwa]; omega
        have hxn : x = -xa := by
          rw [← hxa', ← F32.ofNatBits_xor_sign, ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by
            change ExecFloat.Binary.toNatBits xa < 2 ^ 32; omega), toNat_xor_sign hw31, ← hxw,
            ExecFloat.Binary.ofNatBits_toNatBits]
        rw [hxa', ← hxn] at hneg
        have e : crCosF W x = ExecFloat.Binary.ofNatBits y := by
          rw [← hneg, ExecFloat.Binary.ofNatBits_toNatBits]
        rw [e]; exact ⟨hyf, rfl⟩
  · -- NaN and infinities
    intro x hx
    rw [crCosFn_run]
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
      by_contra h; exact hx ((F32.fin_iff_word x).2 h)
    have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
    unfold crCosF
    rw [word_abs_toNat _ (hw x), hinf]; simp only [hlt, ite_false]
    decide

end Mathri.Cos
