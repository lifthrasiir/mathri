/-
The binary64 `tanpi` without FMA: the kernel of `Mathri.Pi.F64.NoFma.RowKernel` at the rows `K` and
`K + 64`, i.e. `sin` and `cos`, with one evaluation of the polynomials, and the quotient of `tan` without
FMA (`Mathri.Tan.tanQN`): `q + ql` within `219·2^-69` of `tan(πx)`, relatively (`tanKerN_spec`), in the
shell of `Mathri.Pi.F64.TauFn`:

* `cr` returns `q + ql` where the ends `q + (ql ∓ 2^-61·q)` agree, else a correctly rounded program;
* `in` returns the ends `q + (ql ∓ w)` where they are neighbours, else a program of enclosures.
-/
module

public import Mathri.Pi.F64.NoFma.RowKernel
public import Mathri.Pi.F64.TauFn
public import Mathri.Tan.Quot
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.Tan Mathri.F64 Mathri.IR Mathri.NoFma FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-! ## The kernel -/

/-- `(q, ql)`. -/
def tanKerN (W : List (BitVec 64)) (i : BitVec 32) (t : Binary64) : Binary64 × Binary64 :=
  tanQN true (rowKerN W i t).1 (rowKerN W i t).2 (rowKerN W (i + 64#32) t).1 (rowKerN W (i + 64#32) t).2

/-- What the kernel's value `(q, ql)` is, for `v = tan(πx)`. -/
structure TanNOK (y : Binary64 × Binary64) (v : ℝ) : Prop where
  fq : Fin64 y.1
  fl : Fin64 y.2
  h1 : |val y.1 + val y.2 - v| ≤ 219 / 2 ^ 69 * |v|
  h2 : |val y.2| ≤ 1 / 2 ^ 48 * |v|
  lo : 1 / 2 ^ 61 ≤ |v|
  hi : |v| ≤ 2 ^ 61

theorem tanKerN_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {W : List (BitVec 64)}
    {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) {i : BitVec 32} {K : ℤ} {t : Binary64} {v : ℝ}
    (hi : (i.toNat : ℤ) % 256 = K % 256) (ft : Fin64 t) (ht : |val t| ≤ 1 / 256)
    (hz : ∃ z : ℤ, 128 * val t = z * 2 ^ (-105 : ℤ))
    (hv : v = Real.tan (K * Real.pi / 128 + val t * Real.pi))
    (h0 : 1 / 2 ^ 61 ≤ |Real.sin (K * Real.pi / 128 + val t * Real.pi)|)
    (h1 : 1 / 2 ^ 61 ≤ |Real.cos (K * Real.pi / 128 + val t * Real.pi)|) : TanNOK (tanKerN W i t) v := by
  obtain ⟨a1, a2, a3, a4⟩ := rowKerN_spec hok hcr hW hi ft ht hz rfl h0
  have e : Real.sin (((K + 64 : ℤ) : ℝ) * Real.pi / 128 + val t * Real.pi) =
      Real.cos (K * Real.pi / 128 + val t * Real.pi) := by
    rw [← Real.sin_add_pi_div_two]; congr 1; push_cast; ring
  obtain ⟨b1, b2, b3, b4⟩ := rowKerN_spec hok hcr hW (Mathri.Cos.idx_add64 hi) ft ht hz rfl (by rw [e]; exact h1)
  rw [e] at b3 b4
  obtain ⟨c1, c2, c3, c4⟩ := tq_specG true (by norm_num) (by norm_num) a1 a2 b1 b2 h0 (Real.abs_sin_le_one _) h1
    (Real.abs_cos_le_one _) a3 a4 b3 b4
  rw [← Real.tan_eq_sin_div_cos, ← hv] at c3 c4
  have hcp : 0 < |Real.cos (K * Real.pi / 128 + val t * Real.pi)| := lt_of_lt_of_le (by norm_num) h1
  have hm : |v| * |Real.cos (K * Real.pi / 128 + val t * Real.pi)| =
      |Real.sin (K * Real.pi / 128 + val t * Real.pi)| := by
    rw [hv, Real.tan_eq_sin_div_cos, abs_div, div_mul_cancel₀ _ hcp.ne']
  refine ⟨c1, c2, c3.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)), c4, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (K * Real.pi / 128 + val t * Real.pi)) (abs_nonneg v)
    linarith only [this, hm, h0]
  · have := mul_le_mul_of_nonneg_left h1 (abs_nonneg v)
    linarith only [this, hm, Real.abs_sin_le_one (K * Real.pi / 128 + val t * Real.pi)]

/-! ## The term -/

/-- One row (`rowSideN`) on `[d, c, s, b, t, pl, ph, sl, sh]`, `b = hi t`. -/
def rowSideNIR : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "h + l = sh + sl + (ph + pl)*t + s*(...). a and b are the high parts of ph and t, so") <|
  .note (.rem "that a*b is exact; u + up = ph*t and h + hp = sh + u, and the rest goes to l.") <|
  .let_ "a" (hiIR (v# 6) 27) <|
  .let_ "u" (.mul64 (v# 0) (v# 4)) <|
  .let_ "up" (.add64 (.mul64 (v# 1) (.sub64 (v# 6) (v# 5))) (.mul64 (.sub64 (v# 8) (v# 1)) (v# 6))) <|
  .let_ "h" (.add64 (v# 11) (v# 1)) <|
  .let_ "hp" (.add64 (.sub64 (v# 12) (v# 0)) (v# 2)) <|
  -- [h', h, u', u, a, d, c, s, b, t, pl, ph, sl, sh]
  .tcons (v# 1) (.tcons (.add64
    (.mul64 (v# 7) (.add64 (.mul64 (.mul64 (v# 11) (v# 9)) (v# 5)) (.mul64 (v# 13) (v# 6))))
    (.add64 (.add64 (v# 0) (v# 12)) (.add64 (.mul64 (v# 10) (v# 9)) (v# 2)))) .tnil)

/-- The quotient (`tanQN true`) on `[cl, ch, sl, sh]`. -/
def tanQNIR : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "(sh + sl)/(ch + cl) as q + r2*inv: both sums renormalized, inv = 1/cH, q = sH*inv,") <|
  .note (.rem "r the exact residue sH - q*cH and r2 the residue of the full quotient.") <|
  .let_ "sH" (.add64 (v# 3) (v# 2)) <|
  .let_ "sL" (.add64 (.sub64 (v# 4) (v# 0)) (v# 3)) <|
  .let_ "cH" (.add64 (v# 3) (v# 2)) <|
  .let_ "cL" (.add64 (.sub64 (v# 4) (v# 0)) (v# 3)) <|
  .let_ "inv" (.div64 (.f64 wTanOne) (v# 1)) <|
  .let_ "q" (.mul64 (v# 4) (v# 0)) <|
  .let_ "r" (resNIR true (v# 0) (v# 3) (v# 5)) <|
  .let_ "r2" (fnmaNIR true (v# 1) (v# 3) (.add64 (v# 0) (v# 5))) <|
  .tcons (v# 2) (.tcons (.mul64 (v# 0) (v# 3)) .tnil)

/-- The kernel, in the context `[t, i]`: `(q, ql)`. -/
def tanKerNIR (W : List (BitVec 64)) : Exp [.f64, .u32] (.tup [.f64, .f64]) :=
  .note (.rem "s = t^2; c and d: cos(pi*t) = 1 + s*c and sin(pi*t) = pi*t*(1 + s*d).") <|
  .let_ "s" (.mul64 (v# 0) (v# 0)) <|
  .let_ "c" (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.f64 wkC2)) (.f64 wkC1))) (.f64 wkC0)) <|
  .let_ "d" (.add64 (.mul64 (v# 1) (.add64 (.mul64 (v# 1) (.f64 wkD2)) (.f64 wkD1))) (.f64 wkD0)) <|
  .let_ "b" (hiIR (v# 3) 26) <|
  -- [b, d, c, s, t, i]
  .note (.rem "\nThe rows of i (sine) and i + 64 (cosine), and the quotient of the two sums.") <|
  .let_ "j" (.shl (v# 5) 2) <|
  .let_ "jp" (.shl (.iadd (v# 6) (.word 64#32)) 2) <|
  -- [j', j, b, d, c, s, t, i]
  .unpack (names := ["sh", "sl"]) (.call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64])
    (params := ["sh", "sl", "ph", "pl", "t", "b", "s", "c", "d"]) "pi64_side_nf" .hot rowSideNIR
    (.tcons (.ofBits64 (.table "" W (v# 1))) (.tcons (.ofBits64 (.table "" W (.iadd (v# 1) (.word 1#32))))
    (.tcons (.ofBits64 (.table "" W (.iadd (v# 1) (.word 2#32))))
    (.tcons (.ofBits64 (.table "" W (.iadd (v# 1) (.word 3#32))))
    (.tcons (v# 6) (.tcons (v# 2) (.tcons (v# 5) (.tcons (v# 4) (.tcons (v# 3) .tnil)))))))))) <|
  -- [sl, sh, j', j, b, d, c, s, t, i]
  .unpack (names := ["ch", "cl"]) (.call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64])
    (params := ["sh", "sl", "ph", "pl", "t", "b", "s", "c", "d"]) "pi64_side_nf" .hot rowSideNIR
    (.tcons (.ofBits64 (.table "" W (v# 2))) (.tcons (.ofBits64 (.table "" W (.iadd (v# 2) (.word 1#32))))
    (.tcons (.ofBits64 (.table "" W (.iadd (v# 2) (.word 2#32))))
    (.tcons (.ofBits64 (.table "" W (.iadd (v# 2) (.word 3#32))))
    (.tcons (v# 8) (.tcons (v# 4) (.tcons (v# 7) (.tcons (v# 6) (.tcons (v# 5) .tnil)))))))))) <|
  -- [cl, ch, sl, sh, …]
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["sh", "sl", "ch", "cl"]) "pi64_quot_nf" .hot tanQNIR
    (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))

theorem tanKerNIR_eval (W : List (BitVec 64)) (i : BitVec 32) (t : Binary64) :
    (tanKerNIR W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons t (.cons i .nil)) =
      ((tanKerN W i t).1, (tanKerN W i t).2, ()) := by
  simp only [tanKerNIR, rowSideNIR, tanQNIR, hiIR, resNIR, fnmaNIR, ↓reduceIte, Exp.evalP, Env.get,
    Env.pushT, List.reverseAux, dkPCall_eval, tanKerN, tanQN, resN, fnmaN, rowKerN, rowSideN, rowPolyN, rowW,
    BitVec.add_zero]
  rfl

/-- `(ql, q)` on top of `[i, t, kf, ax, ux, x]`, from a call of `pi64_tan_nf`. -/
def tanRestNIR {τ : Ty} (W : List (BitVec 64)) (r : Exp [.f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] τ) :
    Exp [.u32, .f64, .f64, .u64, .u64, .f64] τ := rowRestIR "pi64_tan_nf" (tanKerNIR W) false r

theorem tanRestNIR_eval {τ : Ty} (W : List (BitVec 64))
    (r : Exp [.f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] τ) (i : BitVec 32) (t kf : Binary64)
    (ax ux : BitVec 64) (x : Binary64) :
    (tanRestNIR W r).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons i (.cons t (.cons kf (.cons ax (.cons ux (.cons x .nil)))))) =
    r.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (tanKerN W i t).2 (.cons (tanKerN W i t).1
      (.cons i (.cons t (.cons kf (.cons ax (.cons ux (.cons x .nil)))))))) :=
  rowRestIR_eval (k := tanKerN W) (tanKerNIR_eval W) _ false r i t kf ax ux x

variable {T : D1Tab} {W : List (BitVec 64)} {Q : List (ℚ × ℚ)}

/-! ## `cr` -/

private theorem TanNOK.fin {y : Binary64 × Binary64} {v : ℝ} (h : TanNOK y v) : Fin64 (y.1 + y.2) :=
  add_fin h.fq h.fl (fin_le (by
    have a := abs_le_of_sub h.h1; have b := h.hi
    linarith only [a, b, abs_nonneg v]))

/-- The width of the test, `2^-61`. -/
def wtanE : Nat := 0x3c20000000000000

private theorem wtanE_val : Fin64 (ExecFloat.Binary.ofNatBits wtanE : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wtanE : Binary64) = 1 / 2 ^ 61 := by
  have := of_decodes (w := wtanE) (q := 1 / 2 ^ 61) (by decide +kernel)
  push_cast at this; exact this

/-- The result where the test passes, else the second stage's, in the context of `tanRestNIR`. -/
def tanSelNIR (sname : String) (slow : Exp [.f64] .f64) :
    Exp [.f64, .f64, .u32, .f64, .f64, .u64, .u64, .f64] .f64 :=
  .note (.rem "\nRounding test on the quotient h + l: lo and hi are h + l with the error bound") <|
  .note (.rem "taken off and added. If they agree, h + l is correctly rounded.") <|
  .let_ "v" (.add64 (v# 1) (v# 0))
  (.let_ "lo" (.add64 (v# 2) (.sub64 (v# 1) (.mul64 (v# 2) (.f64 wtanE))))
  (.let_ "hi" (.add64 (v# 3) (.add64 (v# 2) (.mul64 (v# 3) (.f64 wtanE))))
    (.ite (.expect (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) true)
      (v# 2) (qkSlow sname slow (v# 10)))))

/-- Its value. -/
def tanSelN (h l s : Binary64) : Binary64 :=
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h + (l - h * (ExecFloat.Binary.ofNatBits wtanE : Binary64)))) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h + (l + h * (ExecFloat.Binary.ofNatBits wtanE : Binary64)))) then h + l
  else s

/-- The correctly rounded program. -/
def tanCRNFn (W : List (BitVec 64)) (slow : Fn1D) (sname name : String) : Fn1D :=
  tauFn (tanRestNIR W (tanSelNIR sname slow.body)) slow sname name

theorem tanCRNFn_spec (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hW : rowsOK W T.ws T.qs Q = true)
    {slow : Fn1D} (hs : PiSpec64 .tan slow.run none) (sname name : String) :
    PiSpec64 .tan (tanCRNFn W slow sname name).run none := by
  refine tauFn_spec (R := fun x i t => tanSelN (tanKerN W i t).1 (tanKerN W i t).2 (slow.run x))
    (fun i t kf ax ux x => by
      rw [tanRestNIR_eval]
      simp only [tanSelNIR, Exp.evalP, Env.get, qkSlow_eval, decide_eq_true_eq]; rfl) ?_ hs sname name
  intro x t i K v hx hn hvd hi ft ht hz hv h0 h1
  have H := tanKerN_spec hok hcr hW hi ft ht hz hv h0 h1
  dsimp only
  generalize tanKerN W i t = y at H ⊢
  unfold tanSelN
  split_ifs with h
  · obtain ⟨fE, vE⟩ := wtanE_val
    have hv0 := abs_nonneg v
    have a1 := abs_sub_abs_le_abs_sub v (val y.1 + val y.2)
    rw [abs_sub_comm] at a1
    have a2 := abs_add_le (val y.1) (val y.2)
    have a3 := abs_le_of_sub H.h1
    have a4 : |val y.1| ≤ |val y.1 + val y.2| + |val y.2| := by
      have := abs_sub (val y.1 + val y.2) (val y.2); rwa [add_sub_cancel_right] at this
    obtain ⟨q1, q2⟩ := ends_nf (m := 61) ⟨by norm_num, by norm_num⟩ H.fq H.fl fE vE
      (by linarith only [a1, a2, H.h1, H.h2, H.lo]) (by linarith only [a3, a4, H.h2, H.hi])
      (by linarith only [H.h2, H.hi])
    have key := qk_ends H.fq H.fl fE vE (by norm_num) (B := 219 / 2 ^ 69) (by norm_num) (by norm_num) H.h1
      (H.h2.trans (mul_le_mul_of_nonneg_right (by norm_num) hv0)) (le_trans (by norm_num) H.lo) H.hi
      (by rw [← q1, ← q2]; exact congrArg val (qk_eq_of_bits h))
    refine ⟨H.fin, ?_⟩
    change val _ = Model.roundAt fmt v
    rw [add_val H.fin, key v H.h1, key]
    rw [sub_self, abs_zero]; positivity
  · rw [hvd]; exact hs.1 x hx hn

/-! ## `in` -/

/-- `53·2^52 + δ·2^53` for `δ = 7/2^10`. -/
def wNbrTanN : BitVec 64 := 0x0350380000000000#64

/-- The program of strict enclosures. -/
def tanInNFn (W : List (BitVec 64)) (slow : Fn1DI) (sname name : String) : Fn1DI :=
  tauFnI (tanRestNIR W (nbrABIR wNbrTanN (.succ .zero) (.succ .zero) .zero (rowSlowI slow sname (v# 10))))
    slow sname name

theorem tanInNFn_spec (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hW : rowsOK W T.ws T.qs Q = true)
    {slow : Fn1DI} (hs : PiSpec64In .tan slow.run) (sname name : String) :
    PiSpec64In .tan (tanInNFn W slow sname name).run := by
  refine tauFnI_spec (R := fun x i t =>
      nbrSelS (nbrAB wNbrTanN (tanKerN W i t).1 (tanKerN W i t).1 (tanKerN W i t).2) (slow.run x))
    (fun i t kf ax ux x => by
      rw [tanRestNIR_eval, nbrABIR_eval (z := slow.run x) wNbrTanN _ _ _ _ (fun a b c => rfl)]
      rfl)
    ?_ hs sname name
  intro x t i K v hx hn hvd hi ft ht hz hv h0 h1
  have H := tanKerN_spec hok hcr hW hi ft ht hz hv h0 h1
  dsimp only
  generalize tanKerN W i t = y at H ⊢
  obtain ⟨fq, fl, e1, bw, lo, hiv⟩ := H
  have hv0 := abs_nonneg v
  have hlo : 9999 / 10000 * |v| ≤ |val y.1| := by
    have a := abs_sub_abs_le_abs_sub v (val y.1 + val y.2)
    rw [abs_sub_comm] at a
    have b := abs_add_le (val y.1) (val y.2)
    linarith only [a, b, e1, bw, hv0]
  have hlo' : (1 - 1 / 2 ^ 40) * |v| ≤ |val y.1| := by
    have a := abs_sub_abs_le_abs_sub v (val y.1 + val y.2)
    rw [abs_sub_comm] at a
    have b := abs_add_le (val y.1) (val y.2)
    linarith only [a, b, e1, bw, hv0]
  have hhi : |val y.1| ≤ 2 ^ 62 := by
    have a := abs_le_of_sub e1
    have b : |val y.1| ≤ |val y.1 + val y.2| + |val y.2| := by
      have := abs_sub (val y.1 + val y.2) (val y.2); rwa [add_sub_cancel_right] at this
    linarith only [a, b, bw, hiv]
  refine nbrSelS_enclX (fun h' => ?_) (by rw [hvd]; exact hs.1 x hx hn)
  refine nbr_ab (D := 7 * 2 ^ 43) (ε := 220 / 2 ^ 69) (κ := 1 / 2 ^ 47) (by decide) (by norm_num)
    (by norm_num) fq fq fl ?_ (by linarith only [abs_nonneg (val y.1)]) (hhi.trans ?_) (by norm_num) ?_ ?_ ?_ h'
  · have h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-62 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    refine h1.trans ?_
    rw [show (2 : ℝ) ^ (-62 : ℤ) = 1 / 2 ^ 62 by norm_num]
    linarith only [hlo, lo]
  · rw [show (2 : ℝ) ^ 62 = 2 ^ (62 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · linarith only [bw, hlo, hv0]
  · linarith only [e1, hlo', hv0]
  · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    norm_num

end Mathri.Pi
