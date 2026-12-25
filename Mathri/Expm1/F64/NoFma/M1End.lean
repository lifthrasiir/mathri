/-
The ends of the fast paths of the binary64 `b^x - 1` (`Mathri.Expm1.F64.M1Fn`) without FMA, on the same
kernels (`M1Ker`, `M1OK`): with `A = t - 1`, exact, and `p = t·q`, whose rounding costs only
`0.7·2^-63·t`, since `|q| ≤ 679·10^-6`,

    cr:  d = t·D;  A + (p - d), if it equals A + (p + d), else slow(x)
    pN:  A + p
    in:  w = (half a unit of A) - t·D
         [A + (p - w), A + (p + w)] if they are neighbours, else slow(x)

`m1CREndN_spec`, `m1PN_near`, `m1PN_faithful` and `m1InEndsN_spec` are the counterparts of
`m1CREnd_spec`, `m1P_faithful` and `m1InEnds_spec` (`Mathri.Expm1.F64.M1End`).
-/
module

public import Mathri.Expm1.F64.M1End
import Mathri.Exp.F64.CR.QuickH
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `53·2^52 + 4`: `nbrHalf` is then `2^i·(1 - 4·2^-53)`, which leaves room for the roundings of `w`. -/
def wNbrMN : BitVec 64 := 0x0350000000000004#64

/-! ## The models -/

/-- `RN(t - 1 + t·q)` when it passes the rounding test, else `z`. -/
def m1CREndN (D : Nat) (t q z : Binary64) : Binary64 :=
  let A := t - d64 wOne64
  let p := t * q
  let d := t * d64 D
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (A + (p - d))) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (A + (p + d)))
  then A + (p - d) else z

/-- The ends of `t - 1 + t·q`. -/
def m1InEndsN (D : Nat) (t q : Binary64) : Binary64 × Binary64 :=
  let A := t - d64 wOne64
  let p := t * q
  let w := nbrHalf wNbrMN A - t * d64 D
  (A + (p - w), A + (p + w))

def m1CRFN (K : M1Ker) (lo hi : BitVec 64) (D : Nat) (slow : Binary64 → Binary64) :
    Binary64 → Binary64 :=
  quickShellF lo hi (fun x => m1CREndN D (K.T x) (K.Q x) (slow x)) slow

def m1PFN (K : M1Ker) (lo hi : BitVec 64) (slow : Binary64 → Binary64) : Binary64 → Binary64 :=
  quickShellF lo hi (fun x => (K.T x - d64 wOne64) + K.T x * K.Q x) slow

def m1InFN (K : M1Ker) (lo hi : BitVec 64) (D : Nat) (slow : Binary64 → Binary64 × Binary64) :
    Binary64 → Binary64 × Binary64 :=
  quickShellF lo hi (fun x => nbrSelS (m1InEndsN D (K.T x) (K.Q x)) (slow x)) slow

/-! ## The programs -/

/-- Correctly rounded, given a correctly rounded `slow`. -/
def m1CRnFn (K : M1Ker) (lo hi : BitVec 64) (D : Nat) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, quickShellIR lo hi
    (K.ir
      -- A: [A, …]
      (.let_ (.sub64 (.var K.t) (.f64 wOne64))
      -- p: [p, A, …]
      (.let_ (.mul64 (.var K.t.succ) (.var K.q.succ))
      -- d: [d, p, A, …]
      (.let_ (.mul64 (.var K.t.succ.succ) (.f64 D))
      -- y: [y, d, p, A, …]
      (.let_ (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
        (.ite (.eq (.bits64 (v# 0)) (.bits64 (.add64 (v# 3) (.add64 (v# 2) (v# 1))))) (v# 0)
          (slow.cold slowName (.var K.x.succ.succ.succ.succ))))))))
    (slow.cold slowName (v# 0))⟩

/-- The kernel's result, with no test. -/
def m1PnFn (K : M1Ker) (lo hi : BitVec 64) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, quickShellIR lo hi
    (K.ir (.add64 (.sub64 (.var K.t) (.f64 wOne64)) (.mul64 (.var K.t) (.var K.q))))
    (slow.cold slowName (v# 0))⟩

/-- The two ends, with the neighbour test. -/
def m1InnFn (K : M1Ker) (lo hi : BitVec 64) (D : Nat) (slow : Fn1DI) (slowName name : String) :
    Fn1DI :=
  ⟨name, quickShellIR lo hi
    (K.ir
      -- A: [A, …]
      (.let_ (.sub64 (.var K.t) (.f64 wOne64))
      -- p: [p, A, …]
      (.let_ (.mul64 (.var K.t.succ) (.var K.q.succ))
      -- w: [w, p, A, …]
      (.let_ (.sub64 (Mathri.F64.nbrHalfIR wNbrMN (v# 1)) (.mul64 (.var K.t.succ.succ) (.f64 D)))
      -- lo: [lo, w, p, A, …]
      (.let_ (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
      -- hi: [hi, lo, w, p, A, …]
      (.let_ (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
        (Mathri.F64.nbrEndSIR (slow.cold slowName (.var K.x.succ.succ.succ.succ.succ)))))))))
    (slow.cold slowName (v# 0))⟩

section run
variable (K : M1Ker) (lo hi : BitVec 64) (D : Nat) (slowName name : String) (x : Binary64)

theorem m1CRnFn_run (slow : Fn1D) :
    (m1CRnFn K lo hi D slow slowName name).run x = m1CRFN K lo hi D slow.run x := by
  unfold m1CRnFn quickShellIR m1CRFN quickShellF Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, K.ir_eval, Fn1D.cold_eval, K.x_get]
  rfl

theorem m1PnFn_run (slow : Fn1D) :
    (m1PnFn K lo hi slow slowName name).run x = m1PFN K lo hi slow.run x := by
  unfold m1PnFn quickShellIR m1PFN quickShellF Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, K.ir_eval, Fn1D.cold_eval]
  rfl

theorem m1InnFn_run (slow : Fn1DI) :
    (m1InnFn K lo hi D slow slowName name).run x = m1InFN K lo hi D slow.run x := by
  unfold m1InnFn quickShellIR m1InFN quickShellF Fn1DI.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, K.ir_eval, Mathri.F64.nbrEndSIR,
    Mathri.F64.nbrHalfIR, Fn1DI.cold_eval, K.x_get]
  unfold nbrSelS m1InEndsN nbrOKS nbrHalf M1Ker.T M1Ker.Q
  split_ifs <;> rfl

end run

/-! ## The proofs -/

/-- `p = t·q`. -/
private theorem prodN {t q : Binary64} {Y ε : ℝ} (h : M1OK t q Y ε) :
    0 < val t ∧ |val t| ≤ 2 ^ 12 ∧ Fin64 (t * q) ∧
      |val (t * q) - val t * val q| ≤ 679 / 10 ^ 6 * val t / 2 ^ 53 + 1 / 2 ^ 200 ∧
      |val (t * q)| ≤ 6791 / 10 ^ 7 * val t ∧ 1 / 2 ^ 200 ≤ val t / 2 ^ 180 := by
  obtain ⟨ft, fq, t1, t2, -, hq, -⟩ := h
  have ht0 : 0 < val t := lt_of_lt_of_le (by norm_num) t1
  have hta : |val t| ≤ 2 ^ 12 := by rw [abs_of_pos ht0]; exact t2
  obtain ⟨fp, ep, -⟩ := rn_mul ft fq hta hq (by norm_num)
  have hm : |val t * val q| ≤ 679 / 10 ^ 6 * val t := by
    rw [abs_mul, abs_of_pos ht0, mul_comm]; exact mul_le_mul_of_nonneg_right hq ht0.le
  have ep' : |val (t * q) - val t * val q| ≤ 679 / 10 ^ 6 * val t / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [u_val] at ep; linarith only [ep, hm, η_le]
  refine ⟨ht0, hta, fp, ep', ?_, by norm_num at t1 ⊢; linarith only [t1]⟩
  have := abs_le_of_sub ep'
  norm_num at this t1 hm ⊢; linarith only [this, hm, t1]

/-- `t·D`. -/
private theorem prodD {t : Binary64} {D : ℕ} {d : ℚ} (hD : decodes D d = true) (hd0 : 0 < d)
    (hd2 : d ≤ 1 / 2 ^ 59) (ft : Fin64 t) (ht0 : 0 < val t) (hta : |val t| ≤ 2 ^ 12) :
    Fin64 (t * d64 D) ∧ |val (t * d64 D) - d * val t| ≤ d * val t / 2 ^ 53 + 1 / 2 ^ 200 := by
  obtain ⟨fD, vD⟩ := of_decodes hD
  have vD : val (d64 D) = d := vD
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hd2' : (d : ℝ) ≤ 1 / 2 ^ 59 := by
    have := (Rat.cast_le (K := ℝ)).2 hd2; push_cast at this; exact this
  obtain ⟨fd, ed, -⟩ := rn_mul (B := 1 / 2 ^ 59) ft fD hta (by rw [vD, abs_of_pos hd0']; exact hd2')
    (by norm_num)
  refine ⟨fd, ?_⟩
  rw [vD, mul_comm (val t), u_val, abs_of_pos (mul_pos hd0' ht0)] at ed
  linarith only [ed, η_le]

/-- **The rounding test without FMA.** -/
theorem m1CREndN_spec {D : ℕ} {d ε : ℚ} (hD : decodes D d = true)
    (hd : ε + 13583 / 10 ^ 7 / 2 ^ 53 ≤ d) (hd2 : d ≤ 1 / 2 ^ 59) {t q z : Binary64} {Y : ℝ}
    (h : M1OK t q Y ε) (hz : Fin64 z ∧ val z = Model.roundAt fmt Y) :
    Fin64 (m1CREndN D t q z) ∧ val (m1CREndN D t q z) = Model.roundAt fmt Y := by
  obtain ⟨ht0, hta, fp, ep, hp, hη⟩ := prodN h
  obtain ⟨ft, fq, t1, t2, hg, hq, hV⟩ := h
  have hd' : (ε : ℝ) + 13583 / 10 ^ 7 / 2 ^ 53 ≤ d := by
    have := (Rat.cast_le (K := ℝ)).2 hd; push_cast at this; exact this
  have hε : 0 ≤ (ε : ℝ) := by
    by_contra hc
    have := mul_neg_of_neg_of_pos (not_le.1 hc) ht0
    linarith only [(abs_nonneg _).trans hV, this]
  have hd0 : 0 < d := by
    have : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hd'
    exact_mod_cast this
  have hd2' : (d : ℝ) ≤ 1 / 2 ^ 59 := by
    have := (Rat.cast_le (K := ℝ)).2 hd2; push_cast at this; exact this
  obtain ⟨fA, vA, hAa⟩ := m1SubOne ft ht0 t2 hg
  obtain ⟨fd, ed⟩ := prodD hD hd0 hd2 ft ht0 hta
  have hdt := mul_le_mul_of_nonneg_right hd2' ht0.le
  have hdt0 : 0 < (d : ℝ) * val t := mul_pos (by exact_mod_cast hd0) ht0
  have hda : |val (t * d64 D)| ≤ val t / 2 ^ 58 := by
    have := abs_le_of_sub ed
    rw [abs_of_pos hdt0] at this
    norm_num at this hdt hη ⊢; linarith only [this, hdt, hη, ht0]
  unfold m1CREndN
  dsimp only
  set A := t - d64 wOne64
  set p := t * q
  set e := t * d64 D
  obtain ⟨fm, em, am⟩ := rn_sub fp fd hp hda (by norm_num at t2 ⊢; linarith only [t2])
  obtain ⟨fa, ea, aa⟩ := rn_add fp fd hp hda (by norm_num at t2 ⊢; linarith only [t2])
  have hb : 2 ^ 13 + (2 * (6791 / 10 ^ 7 * val t + val t / 2 ^ 58) + 1) ≤ (2 : ℝ) ^ 64 := by
    norm_num at t2 ⊢; linarith only [t2]
  obtain ⟨gl, -, -⟩ := rn_add fA fm hAa am hb
  obtain ⟨gh, -, -⟩ := rn_add fA fa hAa aa hb
  split_ifs with hc
  · refine ⟨gl, ?_⟩
    rw [add_val gl]
    have b1 := (abs_sub (val p) (val e)).trans (add_le_add hp hda)
    have b2 := (abs_add_le (val p) (val e)).trans (add_le_add hp hda)
    rw [u_val] at em ea
    obtain ⟨V1, V2⟩ := abs_le.1 hV
    obtain ⟨p1, p2⟩ := abs_le.1 ep
    obtain ⟨d1, d2⟩ := abs_le.1 ed
    have k := mul_le_mul_of_nonneg_right hd' ht0.le
    have m2 := (abs_le.1 em).2
    have a1 := (abs_le.1 ea).1
    have hη2 := η_le
    have hl : val A + val (p - e) ≤ Y := by
      rw [vA]; norm_num at *; linarith only [V2, p2, d1, k, m2, b1, hη, hη2, ht0, hdt]
    have hh : Y ≤ val A + val (p + e) := by
      rw [vA]; norm_num at *; linarith only [V1, p1, d1, k, a1, b2, hη, hη2, ht0, hdt]
    exact quickSqueeze gh (fun _ => add_val gl) (add_val gh) hc le_rfl (hl.trans hh) hl hh
  · exact hz

/-- With no test: `t - 1 + t·q` with its two roundings. -/
theorem m1PN_near {t q : Binary64} {Y ε : ℝ} (h : M1OK t q Y ε) :
    Fin64 ((t - d64 wOne64) + t * q) ∧
      val ((t - d64 wOne64) + t * q) = Model.roundAt fmt (val (t - d64 wOne64) + val (t * q)) ∧
      |val (t - d64 wOne64) + val (t * q) - Y| ≤ (ε + 6791 / 10 ^ 7 / 2 ^ 53) * val t := by
  obtain ⟨ht0, hta, fp, ep, hp, hη⟩ := prodN h
  obtain ⟨ft, fq, t1, t2, hg, hq, hV⟩ := h
  obtain ⟨fA, vA, hAa⟩ := m1SubOne ft ht0 t2 hg
  obtain ⟨gy, -, -⟩ := rn_add fA fp hAa hp (by norm_num at t2 ⊢; linarith only [t2])
  refine ⟨gy, add_val gy, ?_⟩
  rw [vA, show val t - 1 + val (t * q) - Y =
    (val (t * q) - val t * val q) + (val t * val q + val t - (Y + 1)) by ring]
  refine (abs_add_le _ _).trans ?_
  norm_num at ep hη ⊢; linarith only [ep, hV, hη, ht0]

/-- **With no test**: faithful where the error is at most `2^-54·|Y|`. -/
theorem m1PN_faithful {t q : Binary64} {Y ε : ℝ} (h : M1OK t q Y ε)
    (hY : (ε + 6791 / 10 ^ 7 / 2 ^ 53) * val t ≤ |Y| / 2 ^ 54) :
    Fin64 ((t - d64 wOne64) + t * q) ∧ |val ((t - d64 wOne64) + t * q) - Y| ≤ ulp Y := by
  obtain ⟨gy, vy, ey⟩ := m1PN_near h
  refine ⟨gy, ?_⟩
  rw [vy]
  refine faithful ?_
  have := ulp_ge Y
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  linarith only [ey, hY, this]

/-- **The neighbour test without FMA.** -/
theorem m1InEndsN_spec {D : ℕ} {d ε : ℚ} (hD : decodes D d = true)
    (hd : ε + 13583 / 10 ^ 7 / 2 ^ 53 ≤ d) (hd2 : d ≤ 1 / 2 ^ 59) {t q : Binary64}
    {Y : ℝ} (h : M1OK t q Y ε) (hA : d * val t ≤ 2499 / 10000 / 2 ^ 54 * |val t - 1|)
    (hn : nbrOKS (m1InEndsN D t q).1 (m1InEndsN D t q).2) :
    EnclX (m1InEndsN D t q).1 (m1InEndsN D t q).2 Y := by
  have hd' : (ε : ℝ) + 13583 / 10 ^ 7 / 2 ^ 53 ≤ d := by
    have := (Rat.cast_le (K := ℝ)).2 hd; push_cast at this; exact this
  obtain ⟨-, hta, fp, ep, hp, hη⟩ := prodN h
  obtain ⟨hε, ht0, fA, vA, hAa, hAt, fw0, i, hi, vw0, hdt, hI1, hIt, hIlo⟩ :=
    m1In_pre (K := wNbrMN) (κ := 4) (by decide) (by norm_num) (by norm_num) (by norm_num) hd' h hA
  have hd0 : 0 < d := by
    have : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hd'
    exact_mod_cast this
  obtain ⟨ft, -, t1, t2, -, -, -⟩ := id h
  obtain ⟨fe, ee⟩ := prodD hD hd0 hd2 ft ht0 hta
  unfold m1InEndsN at hn ⊢
  dsimp only at hn ⊢
  set A := t - d64 wOne64
  set p := t * q
  set e := t * d64 D
  set I : ℝ := 2 ^ i with hI
  have hdt0 : 0 < (d : ℝ) * val t := mul_pos (by exact_mod_cast hd0) ht0
  have hηI : (1 : ℝ) / 2 ^ 200 ≤ I / 2 ^ 100 := by norm_num at hIlo ⊢; linarith only [hIlo]
  have hη2 := η_le
  push_cast at vw0
  -- `w`
  obtain ⟨e1, e2⟩ := abs_le.1 ee
  have hea : |val e| ≤ I := by
    rw [abs_le]; constructor <;> norm_num at e1 e2 hdt hηI ⊢ <;>
      linarith only [e1, e2, hdt, hdt0, hηI, hi]
  have hw0a : |val (nbrHalf wNbrMN A)| ≤ I := by
    rw [vw0, abs_of_nonneg (mul_nonneg hi.le (by norm_num))]
    norm_num; linarith only [hi]
  have hI2 : I + I ≤ 2 ^ 64 := by norm_num at hI1 ⊢; linarith only [hI1]
  obtain ⟨fw, ew, -⟩ := rn_sub fw0 fe hw0a hea hI2
  rw [vw0, u_val] at ew
  have hw1 : |I * (1 - 4 / 2 ^ 53) - val e| ≤ I := by
    rw [abs_le]; constructor <;> norm_num at e1 e2 hdt hηI ⊢ <;>
      linarith only [e1, e2, hdt, hdt0, hηI, hi]
  have ew : |val (nbrHalf wNbrMN A - e) - (I * (1 - 4 / 2 ^ 53) - d * val t)| ≤
      I / 2 ^ 53 * (3 / 2) := by
    obtain ⟨w1, w2⟩ := abs_le.1 ew
    rw [abs_le]; constructor <;> norm_num at w1 w2 e1 e2 hw1 hηI hdt hη2 ⊢ <;>
      linarith only [w1, w2, e1, e2, hw1, hηI, hdt, hη2, hi]
  set w := nbrHalf wNbrMN A - e
  obtain ⟨w1, w2⟩ := abs_le.1 ew
  have hwa : |val w| ≤ 2 * I := by
    rw [abs_le]; constructor <;> norm_num at w1 w2 hdt ⊢ <;> linarith only [w1, w2, hdt, hdt0, hi]
  -- the two ends
  have hS : 6791 / 10 ^ 7 * val t + 2 * I ≤ 2 ^ 64 := by
    norm_num at t2 hI1 ⊢; linarith only [t2, hI1]
  obtain ⟨ff, ef, -⟩ := rn_sub fp fw hp hwa hS
  obtain ⟨fg, eg, -⟩ := rn_add fp fw hp hwa hS
  have b1 := (abs_sub (val p) (val w)).trans (add_le_add hp hwa)
  have b2 := (abs_add_le (val p) (val w)).trans (add_le_add hp hwa)
  rw [u_val] at ef eg
  obtain ⟨f1, f2⟩ := abs_le.1 ef
  obtain ⟨g1, g2⟩ := abs_le.1 eg
  obtain ⟨p1, p2⟩ := abs_le.1 ep
  obtain ⟨m1, m2⟩ := abs_le.1 hp
  obtain ⟨wa1, wa2⟩ := abs_le.1 hwa
  refine m1In_post (κ := 4) (d := d) (E := 135825 / 10 ^ 8 / 2 ^ 53 * val t + I / 2 ^ 53 * (7 / 2))
    h ht0 fA vA hAa hAt hi (by norm_num) (by norm_num) hdt ff fg ?_ ?_ ?_ ?_ ?_ hn
  · rw [abs_le]; constructor <;> norm_num at f1 f2 w1 w2 p1 p2 b1 hηI hη2 hη hIt ⊢ <;>
      linarith only [f1, f2, w1, w2, p1, p2, b1, hηI, hη2, hη, hIt, hi, ht0]
  · rw [abs_le]; constructor <;> norm_num at g1 g2 w1 w2 p1 p2 b2 hηI hη2 hη hIt ⊢ <;>
      linarith only [g1, g2, w1, w2, p1, p2, b2, hηI, hη2, hη, hIt, hi, ht0]
  · rw [abs_le]; constructor <;> norm_num at f1 f2 m1 m2 b1 hIt hηI hη2 ⊢ <;>
      linarith only [f1, f2, m1, m2, b1, wa1, wa2, hIt, hηI, hη2, hi, ht0]
  · rw [abs_le]; constructor <;> norm_num at g1 g2 m1 m2 b2 hIt hηI hη2 ⊢ <;>
      linarith only [g1, g2, m1, m2, b2, wa1, wa2, hIt, hηI, hη2, hi, ht0]
  · have := mul_le_mul_of_nonneg_right hd' ht0.le
    change _ < I * _ + _
    norm_num at this ⊢; linarith only [this, hi, ht0]

end Mathri.Expm1
