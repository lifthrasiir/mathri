/-
`mathri_i0f_p0_any` and `mathri_i1f_p0_any` (`anyFn`): `I₀` and `I₁` within an ulp in every rounding
mode, with no axiom, which `mathri_i0f_p0` and `mathri_i1f_p0` run outside round-to-nearest: the series
of the `p0` programs in binary64 in the caller's mode, each rounding counted twice, times the factor of the mode that
makes the conversion to binary32 faithful (`Mathri.Special.F32.close_sgn`).
-/
module

public import Mathri.Special.BesselI.Promise
public import Mathri.Special.BesselI.F32.P0.Inst
public import Mathri.Special.F32.DirRnd
public import Mathri.Registry.Base
public import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Decode
import Mathri.F32.RoundUlp

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BesselI.F32.P0.Any

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BesselI
open Mathri.Special.F32 (dirIR dirIR_evalM dirM dirSIR dirSIR_evalM dirSM dirSM_zero dl dl_abs dir_pos Rl.dir close_dir close_sgn)
open Mathri.Special.BesselI.F32 (Rl)
open Mathri.F32 (wordAbs32 wordOf inf32 ninf32)

/-! ## The program -/

/-- The sign bit of `x` in a word of 64 bits, from the words of `x` and `|x|`. -/
def sgIR {Γ : List Ty} (ux ax : Exp Γ .u32) : Exp Γ .u64 := .shl (.zext (.isub ux ax)) 32

/-- `spIR` with the last rounding in the caller's mode. An odd function is that of `|x|`, with the sign in the factor. -/
def anyIR (fm odd : Bool) (T : BitVec 32) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat)) :
    Exp [.f32] .f32 :=
  .note (.rem "The series in binary64 in the current mode, times 1 + 2^-25 or 1 - 2^-25 against the last rounding.") <|
  .let_ "ux" (.bits (v# 0)) (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (.isub (v# 0) (.word loW)) (.word (T - loW)))
    (.let_ "h" (.mul64 (.ext (if odd then .ofBits (v# 0) else v# 2)) (.f64 0x3fe0000000000000))
      (.let_ "t" (.mul64 (v# 0) (v# 0))
        (if odd then .rnd (.mul64 (.mul64 (v# 1) (segIR fm w ws S)) (dirSIR (sgIR (v# 3) (v# 2))))
          else .rnd (.mul64 (segIR fm w ws S) dirIR))))
    (.note (.rem (if odd then "|x| < 2^-13: x/2; large: +-inf, or NaN" else "|x| < 2^-13: 1; large: +inf, or NaN")) <|
     .let_ "r" (if odd then .mul (v# 2) (.f32 0x3f000000)
        else .f32 0x3f800000) <|
     .let_ "e" (.ofBits (coldWIR odd (v# 2) (v# 1))) <|
     .ite (.ult (v# 2) (.word loW)) (v# 1) (v# 0))))

/-! ## The model in a mode -/

section
variable (m : Mode)

/-- `a·b + c` in the mode `m`, with one rounding or two. -/
def maM (fm : Bool) (a b c : Binary64) : Binary64 :=
  if fm then ExecFloat.Binary.fma a b c m else add64M m (mul64M m a b) c

/-- `hornF` in the mode `m`. -/
def hornM (fm : Bool) (t : Binary64) (w : Nat) : List Nat → Binary64
  | [] => f64w w
  | v :: vs => maM m fm (hornM fm t v vs) t (f64w w)

/-- `segF` in the mode `m`. -/
def segM (fm : Bool) (ax : BitVec 32) (t : Binary64) (w : Nat) (ws : List Nat) :
    List (BitVec 32 × Nat) → Binary64
  | [] => hornM m fm t w ws
  | r :: rs => if ax.toNat < r.1.toNat then hornM m fm t w (ws.take r.2) else segM fm ax t w ws rs

/-- `x/2` in the mode `m`. -/
def halfM (x : Binary32) : Binary64 := mul64M m (extM m x) (f64w 0x3fe0000000000000)

/-- The binary64 that `anyIR` rounds. -/
def besYM (fm odd : Bool) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat)) (x : Binary32) :
    Binary64 :=
  let p := segM m fm (wordOf x &&& 0x7fffffff#32) (mul64M m (halfM m x) (halfM m x)) w ws S
  if odd then mul64M m (halfM m x) p else p

/-- `sgIR` of the words. -/
def sgW (ux ax : BitVec 32) : BitVec 64 := (ux - ax).setWidth 64 <<< 32

/-- `|x|`, from its word. -/
def absW (x : Binary32) : Binary32 := ExecFloat.Binary.ofNatBits (wordOf x &&& 0x7fffffff#32).toNat

/-- The polynomial of the series in `t = h²`, for the row of the word `ax`. -/
def serM (fm : Bool) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat)) (ax : BitVec 32) (h : Binary64) : Binary64 :=
  segM m fm ax (mul64M m h h) w ws S

/-- The program in the mode `m`. -/
def anyF (fm odd : Bool) (T : BitVec 32) (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat))
    (x : Binary32) : Binary32 :=
  let ax := wordOf x &&& 0x7fffffff#32
  if (ax - loW).toNat < (T - loW).toNat then
    (if odd then rndM m (mul64M m (mul64M m (halfM m (absW x)) (serM m fm w ws S ax (halfM m (absW x)))) (dirSM m (sgW (wordOf x) ax)))
      else rndM m (mul64M m (serM m fm w ws S ax (halfM m x)) (dirM m)))
  else if ax.toNat < loW.toNat then
    (if odd then half32 m x else ExecFloat.Binary.ofNatBits 0x3f800000)
  else ExecFloat.Binary.ofNatBits (coldW odd (wordOf x) ax).toNat

end

/-! ### The program is the model -/

section
variable (m : Mode) (fm : Bool) (t X : Binary64) (ax ux : BitVec 32) (x : Binary32)

/-- The environment of the series. -/
abbrev env : Env Ctx := .cons t (.cons X (.cons ax (.cons ux (.cons x .nil))))

/-- The constants of the pool. -/
abbrev pool : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

private theorem maIR_evalM (a b c : Exp Ctx .f64) :
    (maIR fm a b c).evalM m pool (env t X ax ux x) =
      maM m fm (a.evalM m pool (env t X ax ux x)) (b.evalM m pool (env t X ax ux x))
        (c.evalM m pool (env t X ax ux x)) := by
  cases fm <;> rfl

private theorem hornIR_evalM (vs : List Nat) :
    ∀ w, (hornIR fm w vs).evalM m pool (env t X ax ux x) = hornM m fm t w vs := by
  induction vs with
  | nil => intro w; rfl
  | cons v vs ih =>
    intro w
    rw [hornIR, maIR_evalM, ih v]
    rfl

/-- `hornToF` in the mode `m`. -/
def hornToM (a : Binary64) : List Nat → Binary64
  | [] => a
  | v :: vs => maM m fm (hornToM a vs) t (f64w v)

private theorem hornToIR_evalM (a : Exp Ctx .f64) :
    ∀ vs, (hornToIR fm a vs).evalM m pool (env t X ax ux x) =
      hornToM m fm t (a.evalM m pool (env t X ax ux x)) vs
  | [] => rfl
  | v :: vs => by
    rw [hornToIR, maIR_evalM, hornToIR_evalM a vs]
    rfl

private theorem hornM_append (v : Nat) (vs : List Nat) :
    ∀ (as : List Nat) (w : Nat),
      hornM m fm t w (as ++ v :: vs) = hornToM m fm t (hornM m fm t v vs) (w :: as)
  | [], _ => rfl
  | a :: as, w => by
    show maM m fm (hornM m fm t a (as ++ v :: vs)) t (f64w w) = _
    rw [hornM_append v vs as a]; rfl

/-- The model of `segGoIR`, each row with a chain of its own. -/
private def segGoM (w : Nat) (ws : List Nat) (k : Nat) : List (BitVec 32 × Nat) → Binary64
  | [] => hornM m fm t w ws
  | r :: rs => if ax.toNat < r.1.toNat then hornM m fm t w (ws.take (r.2 - k))
      else segGoM w ws k rs

private theorem segGoM_zero (w : Nat) (ws : List Nat) :
    ∀ S, segGoM m fm t ax w ws 0 S = segM m fm ax t w ws S
  | [] => rfl
  | r :: rs => by simp only [segGoM, segM, segGoM_zero w ws rs, Nat.sub_zero]

private theorem segGoM_append (w v k : Nat) (as vs : List Nat) :
    ∀ S : List (BitVec 32 × Nat), (∀ r ∈ S, k + as.length + 1 ≤ r.2) →
      segGoM m fm t ax w (as ++ v :: vs) k S =
        hornToM m fm t (segGoM m fm t ax v vs (k + as.length + 1) S) (w :: as)
  | [], _ => hornM_append m fm t v vs as w
  | r :: rs, h => by
    have hr := h r List.mem_cons_self
    have ih := segGoM_append w v k as vs rs fun r' m => h r' (List.mem_cons_of_mem _ m)
    have e : (as ++ v :: vs).take (r.2 - k) = as ++ v :: vs.take (r.2 - (k + as.length + 1)) := by
      rw [List.take_append, List.take_of_length_le (by omega),
        show r.2 - k - as.length = r.2 - (k + as.length + 1) + 1 by omega, List.take_succ_cons]
    simp only [segGoM]
    split
    · rw [e, hornM_append]
    · exact ih

private theorem segGoIR_evalM :
    ∀ (S : List (BitVec 32 × Nat)) (w : Nat) (ws : List Nat) (k : Nat),
      (segGoIR fm S w ws k).evalM m pool (env t X ax ux x) = segGoM m fm t ax w ws k S
  | [], _, _, _ => hornIR_evalM _ _ _ _ _ _ _ _ _
  | r :: rs, w, ws, k => by
    rw [segGoIR]
    split
    · rename_i hk
      obtain ⟨h1, h2, h3⟩ := hk
      generalize hv : ws.getD (r.2 - k - 1) 0 = v
      generalize hvs : ws.drop (r.2 - k) = vs
      have hg : ws.getD (r.2 - k - 1) 0 = ws[r.2 - k - 1] := by simp [List.getD, h2]
      have hd : ws.drop (r.2 - k - 1) = v :: vs := by
        rw [List.drop_eq_getElem_cons h2, ← hv, ← hvs, hg,
          show r.2 - k - 1 + 1 = r.2 - k by omega]
      have la : (ws.take (r.2 - k - 1)).length = r.2 - k - 1 := by
        rw [List.length_take]; omega
      have hn : k + (ws.take (r.2 - k - 1)).length + 1 = r.2 := by rw [la]; omega
      have hs : ws = ws.take (r.2 - k - 1) ++ v :: vs := by rw [← hd, List.take_append_drop]
      have hS : ∀ r' ∈ r :: rs, k + (ws.take (r.2 - k - 1)).length + 1 ≤ r'.2 := by
        intro r' m
        rw [hn]
        rcases List.mem_cons.1 m with e | m
        · rw [e]
        · exact of_decide_eq_true (List.all_eq_true.1 h3 r' m)
      have ih := segGoIR_evalM rs v vs r.2
      have key := segGoM_append m fm t ax w v k (ws.take (r.2 - k - 1)) vs (r :: rs) hS
      rw [← hs, hn] at key
      rw [key, hornToIR_evalM]
      congr 1
      simp only [segGoM, Exp.evalM, Env.get, ih, decide_eq_true_eq, Nat.sub_self, List.take_zero]
      rfl
    · have h := hornIR_evalM m fm t X ax ux x (ws.take (r.2 - k)) w
      have ih := segGoIR_evalM rs w ws k
      simp only [segGoM, Exp.evalM, Env.get, h, ih, decide_eq_true_eq]

private theorem segIR_evalM (w : Nat) (ws : List Nat) (S : List (BitVec 32 × Nat)) :
    (segIR fm w ws S).evalM m pool (env t X ax ux x) = segM m fm ax t w ws S :=
  (segGoIR_evalM m fm t X ax ux x S w ws 0).trans (segGoM_zero m fm t ax w ws S)

end

theorem anyIR_runM (m : Mode) (name : String) (fm odd : Bool) (T : BitVec 32) (w : Nat)
    (ws : List Nat) (S : List (BitVec 32 × Nat)) :
    (Fn1.mk name (anyIR fm odd T w ws S)).runM m = anyF m fm odd T w ws S := by
  funext x
  have h := fun t X ax ux => segIR_evalM m fm t X ax ux x w ws S
  unfold env pool at h
  unfold Fn1.runM anyIR anyF serM halfM absW sgW
  cases odd <;>
  · simp only [Exp.evalM, Env.get, h, sgIR, dirIR_evalM, dirSIR_evalM, coldWIR_evalM, decide_eq_true_eq, ite_true, ite_false,
      Bool.false_eq_true]
    split_ifs <;> rfl

/-! ## The error -/

private theorem η_le_c {c : ℝ} (hc : 1 / 2 ^ 1000 ≤ c) : η ≤ 1 / 2 ^ 60 * c := by
  have h1 : η ≤ 1 / 2 ^ 1060 := by
    unfold η
    rw [show (1 : ℝ) / 2 ^ 1060 = 2 ^ (-1060 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h2 : (1 : ℝ) / 2 ^ 1060 = 1 / 2 ^ 60 * (1 / 2 ^ 1000) := by
    rw [one_div_mul_one_div, ← pow_add]
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hc (by positivity))

private theorem u2 : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num

private theorem big : (2 : ℝ) ^ 202 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
  exact pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- One step in any mode. -/
theorem step_errM (m : Mode) (fm : Bool) {h t w : Binary64} {H c ε : ℝ} (fh : Fin64 h)
    (ft : Fin64 t) (fw : Fin64 w) (H0 : 0 ≤ H) (t0 : 0 ≤ val t) (hc : 1 / 2 ^ 1000 ≤ c)
    (hε : 1 / 2 ^ 53 ≤ ε) (hε1 : ε ≤ 1 / 64) (eh : |val h - H| ≤ ε * H)
    (ew : |val w - c| ≤ 1 / 2 ^ 53 * c) (hS : H * val t + c ≤ 2 ^ 200) :
    Fin64 (maM m fm h t w) ∧
      |val (maM m fm h t w) - (H * val t + c)| ≤ (ε + 34 / 2 ^ 56) * (H * val t + c) := by
  have c0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hη := η_le_c hc
  have p0 := mul_nonneg H0 t0
  have e1 : |val h * val t - H * val t| ≤ ε * (H * val t) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg t0, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right eh t0
  have k1 : 1 / 2 ^ 53 * c ≤ ε * c := mul_le_mul_of_nonneg_right hε c0.le
  have k2 : ε * (H * val t) ≤ 1 / 64 * (H * val t) := mul_le_mul_of_nonneg_right hε1 p0
  have k3 : ε * c ≤ 1 / 64 * c := mul_le_mul_of_nonneg_right hε1 c0.le
  have a1 := abs_le.1 e1
  have a2 := abs_le.1 ew
  have hb := big
  rw [show (2 : ℝ) ^ 202 = 4 * 2 ^ 200 by norm_num] at hb
  have hη0 : 0 ≤ η := by unfold η; positivity
  have sum : |val h * val t + val w - (H * val t + c)| ≤
        (ε + 1 / 2 ^ 70) * (H * val t) + 1 / 2 ^ 53 * c ∧
      |val h * val t + val w| ≤ 65 / 64 * (H * val t + c) := by
    have : 0 ≤ 1 / 2 ^ 70 * (H * val t) := by positivity
    constructor <;> rw [abs_le] <;> constructor <;>
      linarith only [p0, c0, k1, k2, k3, a1.1, a1.2, a2.1, a2.2, this]
  cases fm with
  | true =>
    unfold maM
    rw [ite_eq_left rfl]
    have hr : |val h * val t + val w| ≤ 2 ^ (1023 : ℤ) :=
      sum.2.trans (by linarith only [hS, hb, p0, c0])
    obtain ⟨ff, v⟩ := fmaM_val m fh ft fw (by exact hr)
    refine ⟨ff, ?_⟩
    rw [v]
    have r := roundAtM_err m (val h * val t + val w)
    rw [u2] at r
    have := abs_sub_le (Model.roundAt fmt (val h * val t + val w) m) (val h * val t + val w)
      (H * val t + c)
    have k4 : (1 : ℝ) / 2 ^ 70 * (H * val t) ≤ 1 / 2 ^ 70 * (H * val t) := le_rfl
    linarith only [this, r, sum.1, sum.2, hη, p0, c0, k2, k4, k1]
  | false =>
    unfold maM
    rw [ite_eq_right (by decide)]
    have q1 : |val h * val t| ≤ 65 / 64 * (H * val t) := by
      rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, k2, p0]
    obtain ⟨fp, r1⟩ := mulM_err m fh ft (q1.trans (by linarith only [hS, hb, p0, c0]))
    rw [u2] at r1
    change Fin64 (mul64M m h t) at fp
    change |val (mul64M m h t) - val h * val t| ≤ _ at r1
    have r1' := abs_le.1 r1
    have q2 : |val (mul64M m h t) + val w - (H * val t + c)| ≤
        (ε + 17 / 2 ^ 56) * (H * val t) + 1 / 2 ^ 53 * c + 2 * η := by
      rw [abs_le]
      constructor <;> linarith only [r1'.1, r1'.2, q1, a1.1, a1.2, a2.1, a2.2, p0]
    have q3 : |val (mul64M m h t) + val w| ≤ 33 / 32 * (H * val t + c) := by
      have := abs_le.1 q2
      rw [abs_le]; constructor <;> linarith only [this.1, this.2, k2, k3, k1, hη, p0, c0]
    obtain ⟨ff, r⟩ := addM_err m fp fw (q3.trans (by linarith only [hS, hb, p0, c0]))
    refine ⟨ff, ?_⟩
    rw [u2] at r
    have := abs_sub_le (val (add64M m (mul64M m h t) w)) (val (mul64M m h t) + val w)
      (H * val t + c)
    change |val (add64M m (mul64M m h t) w) - (val (mul64M m h t) + val w)| ≤ _ at r
    linarith only [this, r, q2, q3, hη, p0, c0, k1]

/-- **Horner's scheme** in any mode. -/
theorem horn_errM (m : Mode) (fm : Bool) {ν : ℕ} {t : Binary64} (ft : Fin64 t) (t0 : 0 ≤ val t)
    (hF : serF ν (val t) ≤ 2 ^ 200) :
    ∀ (ws : List ℕ) (w j : ℕ), wordsOK ν j (w :: ws) = true → ws.length ≤ 1000 →
      Fin64 (hornM m fm t w ws) ∧ |val (hornM m fm t w ws) - serS ν (val t) j ws.length| ≤
        ((ws.length + 1 : ℕ) : ℝ) * (34 / 2 ^ 56) * serS ν (val t) j ws.length
  | [], w, j, h, _ => by
    obtain ⟨⟨f, e, -⟩, -⟩ := wordsOK_head h
    refine ⟨f, e.trans ?_⟩
    rw [List.length_nil, serS]; push_cast
    have := (bC_pos ν j).le
    linarith only [this]
  | v :: ws, w, j, h, hn => by
    obtain ⟨⟨f, e, hc⟩, h'⟩ := wordsOK_head h
    rw [List.length_cons] at hn
    obtain ⟨fi, ei⟩ := horn_errM m fm ft t0 hF ws v (j + 1) h' (by omega)
    have hb := serS_le ν t0 j (ws.length + 1)
    have hp := (bC_pos ν (j + 1)).le.trans (bC_le_serS ν t0 ws.length (j + 1))
    have hn' : ((ws.length + 1 : ℕ) : ℝ) ≤ 1000 := by exact_mod_cast hn
    have hn0 : (1 : ℝ) ≤ ((ws.length + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    rw [serS] at hb
    have := step_errM m fm fi ft f hp t0 hc (by linarith only [hn0]) (by linarith only [hn']) ei e
      (hb.trans hF)
    rw [hornM, List.length_cons, serS]
    refine ⟨this.1, this.2.trans (le_of_eq ?_)⟩
    push_cast; ring

/-- `n + 1` terms on a range where they suffice. -/
theorem row_errM (m : Mode) (fm : Bool) {e ν D : ℕ} {t : Binary64} (ft : Fin64 t) (t0 : 0 ≤ val t)
    (hF : serF ν (val t) ≤ 2 ^ 200) {w : ℕ} {ws : List ℕ} (hw : wordsOK ν 0 (w :: ws) = true)
    (hl : ws.length ≤ 1000) {c : ℕ × ℕ} (hB : val t ≤ c.2) (ht : termsOK e ν D ws.length c = true) :
    Fin64 (hornM m fm t w ws) ∧
      |val (hornM m fm t w ws) - serF ν (val t)| ≤ 2 * D / 2 ^ 56 * serF ν (val t) := by
  simp only [termsOK, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨ht, he⟩, hD⟩ := ht
  obtain ⟨f, eh⟩ := horn_errM m fm ft t0 hF ws w 0 hw hl
  refine ⟨f, ?_⟩
  have h1 := ser_tail ht t0 hB
  have h2 := serS_le ν t0 0 ws.length
  have hn0 : (0 : ℝ) ≤ ((ws.length + 1 : ℕ) : ℝ) * (34 / 2 ^ 56) := by positivity
  have h3 := eh.trans (mul_le_mul_of_nonneg_left h2 hn0)
  have h4 := abs_sub_le (val (hornM m fm t w ws)) (serS ν (val t) 0 ws.length) (serF ν (val t))
  rw [abs_sub_comm (serS ν (val t) 0 ws.length),
    abs_of_nonneg (a := serF ν (val t) - serS ν (val t) 0 ws.length) (by linarith only [h2])] at h4
  have hD' : ((ws.length + 1 : ℕ) : ℝ) * 34 + 2 ^ (56 - e) ≤ 2 * D := by
    have a : ((ws.length + 1 : ℕ) : ℝ) * 17 + 2 ^ (56 - e) ≤ D := by exact_mod_cast hD
    have b : (0 : ℝ) ≤ 2 ^ (56 - e) := by positivity
    linarith only [a, b]
  have e2 : (1 : ℝ) / 2 ^ e = 2 ^ (56 - e) / 2 ^ 56 := by
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]; congr 1; omega
  rw [e2] at h1
  have h5 := mul_le_mul_of_nonneg_right hD' (serF_pos ν t0).le
  have h6 := mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 56)
  linarith only [h1, h3, h4, h6]

/-- The polynomial the program chooses, in one of the first rows `S`. -/
theorem seg_errM (m : Mode) (fm : Bool) {e ν D : ℕ} {x : Binary32} (hx : F32.Fin32 x)
    {t : Binary64} (ft : Fin64 t) (vt : val t = (F32.val x / 2) ^ 2) (hF : serF ν (val t) ≤ 2 ^ 200)
    {w : ℕ} {ws : List ℕ} (hw : wordsOK ν 0 (w :: ws) = true) (hl : ws.length ≤ 1000)
    (S' : List (BitVec 32 × ℕ)) :
    ∀ (S : List (BitVec 32 × ℕ)) (C : List (ℕ × ℕ)), rowsOK e ν D ws.length S C = true →
      (∃ r ∈ S, (wordOf x &&& 0x7fffffff#32).toNat < r.1.toNat) →
      Fin64 (segM m fm (wordOf x &&& 0x7fffffff#32) t w ws (S ++ S')) ∧
        |val (segM m fm (wordOf x &&& 0x7fffffff#32) t w ws (S ++ S')) - serF ν (val t)| ≤
          2 * D / 2 ^ 56 * serF ν (val t)
  | [], _, _, h => by obtain ⟨r, hr, -⟩ := h; exact absurd hr (by simp)
  | r :: rs, [], h, _ => absurd h (by simp [rowsOK])
  | r :: rs, c :: cs, h, hh => by
    rw [rowsOK, Bool.and_eq_true] at h
    rw [List.cons_append, segM]
    split_ifs with hr
    · have h1 := h.1
      simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := h1
      have hlt : (ws.take r.2).length = r.2 := by rw [List.length_take]; omega
      rw [F32.ax_toNat] at hr
      have h2 := (F32.word_cmp32 hx k1).1 hr
      rw [wq_cast] at h2
      have h3 := (Rat.cast_le (K := ℝ)).2 k3
      push_cast at h3
      refine row_errM m fm ft (by rw [vt]; exact sq_nonneg _) hF ?_ (by omega) (c := c) ?_
        (by rw [hlt]; exact k4)
      · have := wordsOK_take (r.2 + 1) hw
        rwa [List.take_succ_cons] at this
      · rw [vt, ← sq_abs, abs_div, abs_two]
        have h2' : |F32.val x| / 2 ≤ (wq r.1.toNat : ℝ) / 2 := by linarith only [h2]
        exact (pow_le_pow_left₀ (by positivity) h2' 2).trans h3
    · refine seg_errM m fm hx ft vt hF hw hl S' rs cs h.2 ?_
      obtain ⟨r', hr', hr2⟩ := hh
      rcases List.mem_cons.1 hr' with h' | h'
      · exact absurd (h' ▸ hr2) hr
      · exact ⟨r', h', hr2⟩

/-- With no row, all the terms. -/
theorem segM_none (m : Mode) (fm : Bool) (ax : BitVec 32) (t : Binary64) (w : ℕ) (ws : List ℕ) :
    ∀ S : List (BitVec 32 × ℕ), (¬ ∃ r ∈ S, ax.toNat < r.1.toNat) →
      segM m fm ax t w ws S = hornM m fm t w ws
  | [], _ => rfl
  | r :: rs, h => by
    rw [segM, ite_eq_right fun h' => h ⟨r, by simp, h'⟩]
    exact segM_none m fm ax t w ws rs fun ⟨r', h1, h2⟩ => h ⟨r', by simp [h1], h2⟩

/-- `x/2` and its square are exact in every mode. -/
theorem exactM (m : Mode) {x : Binary32} (hx : F32.Fin32 x) :
    (Fin64 (halfM m x) ∧ val (halfM m x) = F32.val x / 2) ∧
      Fin64 (mul64M m (halfM m x) (halfM m x)) ∧
      val (mul64M m (halfM m x) (halfM m x)) = (F32.val x / 2) ^ 2 := by
  obtain ⟨f, v⟩ := extM_spec m hx
  obtain ⟨fh, vh⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  push_cast at vh
  obtain ⟨g1, w1⟩ := half_exact hx
  obtain ⟨g2, w2⟩ := sq_exact hx
  have h0 := abs_nonneg (F32.val x)
  have hb : |F32.val x| ≤ 2 ^ 128 := by exact_mod_cast (F32.abs_val_lt x hx).le
  have one : (2 : ℝ) ^ 256 ≤ 2 ^ (1023 : ℤ) :=
    le_trans (by norm_num : (2 : ℝ) ^ 256 ≤ 2 ^ (256 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have hh : F32.val x * (1 / 2) = F32.val x / 2 := by ring
  have r1 : |val (extM m x) * val (f64w 0x3fe0000000000000)| ≤ 2 ^ (1023 : ℤ) := by
    rw [v, vh, hh, abs_div, abs_two]
    refine le_trans ?_ one
    have e : (2 : ℝ) ^ 128 ≤ 2 ^ 256 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith only [hb, h0, e]
  have g1' : OnGrid (val (extM m x) * val (f64w 0x3fe0000000000000)) := by
    rw [v, vh, hh, ← w1]; exact onGrid_val g1
  obtain ⟨a, b⟩ := mulM_exact m f fh r1 g1'
  have b' : val (halfM m x) = F32.val x / 2 := by
    unfold halfM; exact b.trans (by rw [v, vh, hh])
  refine ⟨⟨a, b'⟩, ?_⟩
  have r2 : |val (halfM m x) * val (halfM m x)| ≤ 2 ^ (1023 : ℤ) := by
    rw [b', abs_mul, abs_div, abs_two]
    refine le_trans (mul_le_mul (show |F32.val x| / 2 ≤ 2 ^ 128 by linarith only [hb, h0])
      (show |F32.val x| / 2 ≤ 2 ^ 128 by linarith only [hb, h0]) (by positivity) (by positivity))
      (le_trans (le_of_eq (by rw [← pow_add])) one)
  have g2' : OnGrid (val (halfM m x) * val (halfM m x)) := by
    rw [b', ← sq, ← w2]; exact onGrid_val g2
  obtain ⟨c, d⟩ := mulM_exact m a a r2 g2'
  exact ⟨c, d.trans (by change val (halfM m x) * val (halfM m x) = _; rw [b', sq])⟩

/-- **The binary64 the program rounds**, from an estimate of the polynomial. -/
theorem besY_ofM (m : Mode) (odd : Bool) {D : ℕ} (hD : D ≤ 2 ^ 27 - 9) {x : Binary32}
    (hx : F32.Fin32 x) (hs : |besG odd.toNat (F32.val x)| ≤ 2 ^ 128)
    (h0 : odd = true → F32.val x ≠ 0) {p : Binary64} (fp : Fin64 p)
    (ep : |val p - serF odd.toNat ((F32.val x / 2) ^ 2)| ≤
      2 * D / 2 ^ 56 * serF odd.toNat ((F32.val x / 2) ^ 2)) :
    Fin64 (if odd then mul64M m (halfM m x) p else p) ∧
      |val (if odd then mul64M m (halfM m x) p else p) - besG odd.toNat (F32.val x)| ≤
        1 / 2 ^ 27 * |besG odd.toNat (F32.val x)| := by
  have hF0 := serF_pos odd.toNat (sq_nonneg (F32.val x / 2))
  have hD' : (D : ℝ) ≤ 2 ^ 27 := by exact_mod_cast hD.trans (by norm_num)
  have hDr : 2 * (D : ℝ) / 2 ^ 56 ≤ 1 / 2 ^ 28 := by linarith only [hD']
  unfold besG at *
  cases odd with
  | false =>
    rw [Bool.toNat_false] at hF0 ep ⊢
    rw [ite_eq_right (by decide), pow_zero, one_mul, abs_of_pos hF0]
    have h1 := mul_le_mul_of_nonneg_right hDr hF0.le
    exact ⟨fp, ep.trans (by linarith only [hF0, h1])⟩
  | true =>
    rw [ite_eq_left rfl]
    obtain ⟨⟨fX, vX⟩, -⟩ := exactM m hx
    have hc : 1 ≤ serF 1 ((F32.val x / 2) ^ 2) := by
      refine le_trans (le_of_eq ?_) ((bC_le_serS 1 (sq_nonneg _) 0 0).trans
        (serS_le 1 (sq_nonneg _) 0 0))
      unfold bC bD; norm_num
    simp only [Bool.toNat_true, pow_one] at *
    have hv : (2 : ℝ) ^ (-149 : ℤ) / 2 ≤ |F32.val x / 2| := by
      have := abs_val_ge hx (h0 trivial)
      rw [abs_div, abs_two]; exact div_le_div_of_nonneg_right this (by norm_num)
    have hv0 : 0 < |F32.val x / 2| := lt_of_lt_of_le (by positivity) hv
    generalize serF 1 ((F32.val x / 2) ^ 2) = Q at *
    generalize F32.val x / 2 = h at *
    have hvF : |h * Q| = |h| * Q := by rw [abs_mul, abs_of_pos hF0]
    rw [hvF] at hs ⊢
    have p0 : 0 < |h| * Q := mul_pos hv0 hF0
    have e1 : |h * val p - h * Q| ≤ 1 / 2 ^ 28 * (|h| * Q) := by
      rw [← mul_sub, abs_mul]
      have h1 := mul_le_mul_of_nonneg_left (ep.trans (mul_le_mul_of_nonneg_right hDr hF0.le))
        hv0.le
      linarith only [h1]
    have hη : η ≤ 1 / 2 ^ 60 * (|h| * Q) := by
      have k1 : (2 : ℝ) ^ (-149 : ℤ) / 2 * 1 ≤ |h| * Q := mul_le_mul hv hc (by norm_num) hv0.le
      have k2 : η ≤ (2 : ℝ) ^ (-210 : ℤ) := by
        unfold η; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have k3 : (2 : ℝ) ^ (-210 : ℤ) = 1 / 2 ^ 60 * (2 ^ (-149 : ℤ) / 2 * 1) := by norm_num
      rw [k3] at k2
      exact k2.trans (mul_le_mul_of_nonneg_left k1 (by norm_num))
    have e2 : |h * val p| ≤ (1 + 1 / 2 ^ 28) * (|h| * Q) := by
      have := abs_sub_abs_le_abs_sub (h * val p) (h * Q)
      rw [hvF] at this; linarith only [this, e1]
    have hr : |val (halfM m x) * val p| ≤ 2 ^ (1023 : ℤ) := by
      rw [vX]
      refine (e2.trans (mul_le_mul_of_nonneg_left hs (by norm_num))).trans ?_
      exact le_trans (by norm_num) (zpow_le_zpow_right₀ (by norm_num) (by norm_num) :
        (2 : ℝ) ^ (130 : ℤ) ≤ _)
    obtain ⟨fy, r⟩ := mulM_err m fX fp hr
    refine ⟨fy, ?_⟩
    rw [vX, u2] at r
    change |val (mul64M m (halfM m x) p) - h * val p| ≤ _ at r
    have := abs_sub_le (val (mul64M m (halfM m x) p)) (h * val p) (h * Q)
    linarith only [this, r, e1, e2, hη, p0]

/-- **The binary64 the program rounds**, below the overflow threshold. -/
theorem besY_specM (m : Mode) (fm odd : Bool) {e D : ℕ} {T : BitVec 32} {w : ℕ} {ws : List ℕ}
    {S : List (BitVec 32 × ℕ)} {C : List (ℕ × ℕ)} {c : ℕ × ℕ}
    (ok : BesOK e odd.toNat D T w ws S C c) {x : Binary32} (hx : F32.Fin32 x)
    (h : |F32.val x| ≤ wordAbs32 (T.toNat - 1)) (h0 : odd = true → F32.val x ≠ 0) :
    Fin64 (besYM m fm odd w ws S x) ∧
      |val (besYM m fm odd w ws S x) - besG odd.toNat (F32.val x)| ≤
        1 / 2 ^ 27 * |besG odd.toNat (F32.val x)| := by
  obtain ⟨hs, hB⟩ := ok.small (abs_nonneg _) h
  rw [div_pow, sq_abs, ← div_pow] at hB
  rw [← abs_besG] at hs
  obtain ⟨-, ft, vt⟩ := exactM m hx
  have hF := ok.F_le h
  rw [← vt] at hF
  have key : Fin64 (segM m fm (wordOf x &&& 0x7fffffff#32) (mul64M m (halfM m x) (halfM m x))
        w ws S) ∧
      |val (segM m fm (wordOf x &&& 0x7fffffff#32) (mul64M m (halfM m x) (halfM m x)) w ws S) -
        serF odd.toNat ((F32.val x / 2) ^ 2)| ≤
          2 * D / 2 ^ 56 * serF odd.toNat ((F32.val x / 2) ^ 2) := by
    rw [← vt]
    by_cases hr : ∃ r ∈ S, (wordOf x &&& 0x7fffffff#32).toNat < r.1.toNat
    · have := seg_errM m fm hx ft vt hF ok.words ok.hlen [] S C ok.rows hr
      rwa [List.append_nil] at this
    · rw [segM_none _ _ _ _ _ _ _ hr]
      exact row_errM m fm ft (by rw [vt]; exact sq_nonneg _) hF ok.words ok.hlen
        (by rw [vt]; exact hB) ok.tail
  exact besY_ofM m odd ok.hD hx (hs.trans (by norm_num)) h0 key.1 key.2

/-! ## The promise -/

theorem absW_spec {x : Binary32} (hx : F32.Fin32 x) : F32.Fin32 (absW x) ∧ F32.val (absW x) = |F32.val x| ∧
    wordOf (absW x) &&& 0x7fffffff#32 = wordOf x &&& 0x7fffffff#32 := by
  have e : absW x = ExecFloat.Binary.abs x := by
    unfold absW
    rw [show (wordOf x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) from
      (F32.toNatBits_abs x).symm, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [e]
  refine ⟨F32.abs_fin hx, F32.val_abs hx, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [F32.ax_toNat, F32.toNatBits_abs, F32.ax_toNat, Nat.mod_mod]

theorem sgW_eq (x : Binary32) : sgW (wordOf x) (wordOf x &&& 0x7fffffff#32) =
    if decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x) = true then 0x8000000000000000#64 else 0#64 := by
  have hb := F32.bits32_lt x
  apply BitVec.eq_of_toNat_eq
  unfold sgW
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_sub, F32.ax_toNat, F32.wordOf_toNat, Nat.shiftLeft_eq]
  by_cases h : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x
  · rw [ite_eq_left (by simpa using h), show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]; omega
  · rw [ite_eq_right (by simpa using h), show (0#64).toNat = 0 from rfl]; omega

/-- `I₁` from `|x|` and the sign. -/
theorem i1_sgn {x : Binary32} (hx : F32.Fin32 x) :
    (if decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x) = true then -besG 1 |F32.val x| else besG 1 |F32.val x|) =
      i1R (F32.val x) := by
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
  rw [i1R_besG, besG, besG, pow_one, pow_one]
  by_cases h : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x
  · rw [ite_eq_left (by simpa using h), abs_of_nonpos (s2 h)]
    rw [show (-F32.val x / 2) ^ 2 = (F32.val x / 2) ^ 2 by ring]; ring
  · rw [ite_eq_right (by simpa using h), abs_of_nonneg (s1 (not_le.1 h))]

private theorem close_fin {y : Binary32} {v : ℝ} (h : Pow.Close32 y v 0) (v0 : v ≠ 0) (hv : |v| ≤ 2 ^ 128 * (1 - 3 / 2 ^ 24)) :
    F32.Fin32 y ∧ |F32.val y - v| ≤ 2 ^ (0 : ℤ) * F32.ulp v := by
  rcases h with h | ⟨-, h⟩
  · exact h
  · exfalso
    rw [zpow_zero, one_mul, Pow.max32] at h
    have u := F32.ulp_le_pow (E := 127) v0 (hv.trans_lt (by norm_num)) (by norm_num)
    norm_num at h hv u; linarith only [h, hv, u]

theorem small32 : 2 ^ 128 * (1 - 3 / 2 ^ 24) ≤ (2 : ℝ) ^ 128 * (1 - 29 / 2 ^ 28) := by norm_num

/-- **`i0f` within an ulp** in every mode. -/
theorem i0_specM (m : Mode) (name : String) (fm : Bool) {T : BitVec 32} {w : ℕ} {ws : List ℕ}
    {S : List (BitVec 32 × ℕ)} {C : List (ℕ × ℕ)} {e D : ℕ} {c : ℕ × ℕ}
    (ok : BesOK e 0 D T w ws S C c) (hl : loW.toNat < T.toNat) :
    I0Spec32 ((IR.Fn1.mk name (anyIR fm false T w ws S)).runM m) 0 := by
  have hf := i0_spec name false fm ok
  rw [besIR_run] at hf
  rw [anyIR_runM]
  have hp : ∀ v, |besG 0 v| = besG 0 v := fun v => abs_of_pos (by
    rw [besG, pow_zero, one_mul]; exact serF_pos 0 (sq_nonneg _))
  refine patch0 hf ok.hT.2.le (fun x hx h => ?_) (fun x hx h => ?_) fun x h => ?_
  · rw [i0R_besG]; exact ((le_abs_self _).trans (small_lt ok hx h).2).trans_lt (by norm_num)
  · by_cases h1 : (wordOf x &&& 0x7fffffff#32).toNat < loW.toNat
    · have e : anyF m fm false T w ws S x = ExecFloat.Binary.ofNatBits 0x3f800000 := by
        unfold anyF
        dsimp only
        rw [ite_eq_right fun c => absurd ((sub_lt hl).1 c).1 (not_le.2 h1), ite_eq_left h1, ite_eq_right (by decide)]
      rw [e]; exact one_close (lo_val hx h1)
    · obtain ⟨hle, hs⟩ := small_lt ok hx h
      have e : anyF m fm false T w ws S x = rndM m (mul64M m (besYM m fm false w ws S x) (dirM m)) := by
        unfold anyF besYM serM
        dsimp only
        rw [ite_eq_left ((sub_lt hl).2 ⟨not_lt.1 h1, h⟩), ite_eq_right (by decide), ite_eq_right (by decide)]
      obtain ⟨fy, ey⟩ := besY_specM m fm false ok hx hle (by simp)
      rw [Bool.toNat_false, hp] at ey
      rw [hp] at hs
      have g1 : 1 ≤ besG 0 (F32.val x) := by
        rw [besG, pow_zero, one_mul]
        refine le_trans (le_of_eq ?_) ((bC_le_serS 0 (sq_nonneg _) 0 0).trans (serS_le 0 (sq_nonneg _) 0 0))
        unfold bC bD; norm_num
      have k := (close_sgn m (show Rl _ _ (1 / 2 ^ 27) from ⟨fy, ey⟩) (by positivity) (by norm_num)
        (le_trans (by norm_num) g1) (hs.trans small32) false)
      simp only [Bool.false_eq_true, ite_false, dirSM_zero] at k
      rw [e, i0R_besG]
      exact close_fin k (by linarith only [g1]) (by rw [hp]; exact hs)
  · have e : anyF m fm false T w ws S x = ExecFloat.Binary.ofNatBits (coldW false (wordOf x) (wordOf x &&& 0x7fffffff#32)).toNat := by
      unfold anyF
      dsimp only
      rw [ite_eq_right fun c => h ((sub_lt hl).1 c).2, ite_eq_right (by omega)]
    rw [e]; exact coldW_far false fm w ws S h

/-- **`i1f` within an ulp** in every mode. -/
theorem i1_specM (m : Mode) (name : String) (fm : Bool) {T : BitVec 32} {w : ℕ} {ws : List ℕ}
    {S : List (BitVec 32 × ℕ)} {C : List (ℕ × ℕ)} {e D : ℕ} {c : ℕ × ℕ}
    (ok : BesOK e 1 D T w ws S C c) (hl : loW.toNat < T.toNat) :
    I1Spec32 ((IR.Fn1.mk name (anyIR fm true T w ws S)).runM m) 0 := by
  have hf := i1_spec name false fm ok
  rw [besIR_run] at hf
  rw [anyIR_runM]
  have lo : ∀ x, (wordOf x &&& 0x7fffffff#32).toNat < loW.toNat → anyF m fm true T w ws S x = half32 m x := fun x h1 => by
    unfold anyF
    dsimp only
    rw [ite_eq_right fun c => absurd ((sub_lt hl).1 c).1 (not_le.2 h1), ite_eq_left h1, ite_eq_left rfl]
  have z : ∀ x, F32.Fin32 x → F32.val x = 0 → anyF m fm true T w ws S x = x := fun x hx h0 => by
    have h := F32.word_zero hx h0
    have hb := F32.bits32_lt x
    rw [lo x (by rw [F32.ax_toNat, h]; decide)]
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000) with e | e
    · rw [show x = ExecFloat.Binary.ofNatBits 0 by rw [← e, ExecFloat.Binary.ofNatBits_toNatBits]]
      cases m <;> decide +kernel
    · rw [show x = ExecFloat.Binary.ofNatBits 0x80000000 by rw [← e, ExecFloat.Binary.ofNatBits_toNatBits]]
      cases m <;> decide +kernel
  refine patch1 hf ok.hT.2.le (fun x hx h => ?_) (fun x hx h => ?_) (fun x h => ?_) z
  · rw [i1R_besG]; exact (small_lt ok hx h).2.trans_lt (by norm_num)
  · by_cases h0 : F32.val x = 0
    · have g : i1R (F32.val x) = 0 := by rw [i1R_besG, h0, besG]; norm_num
      rw [z x hx h0, g, h0, sub_zero, abs_zero, zpow_zero, one_mul]
      refine ⟨hx, ?_⟩
      have := F32.ulp_ge 0
      rwa [abs_zero, mul_zero] at this
    by_cases h1 : (wordOf x &&& 0x7fffffff#32).toNat < loW.toNat
    · rw [lo x h1]; exact half_close m hx (lo_val hx h1)
    obtain ⟨fa, va, wa⟩ := absW_spec hx
    obtain ⟨hle, hs⟩ := small_lt ok hx h
    have a0 : 0 < F32.val (absW x) := by rw [va]; exact abs_pos.2 h0
    have a1 : 1 / 2 ^ 149 ≤ F32.val (absW x) := by
      rw [va]; have := abs_val_ge hx h0
      rwa [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at this
    have q1 : 1 ≤ serF 1 ((F32.val (absW x) / 2) ^ 2) := by
      refine le_trans (le_of_eq ?_) ((bC_le_serS 1 (sq_nonneg _) 0 0).trans (serS_le 1 (sq_nonneg _) 0 0))
      unfold bC bD; norm_num
    have g1 : 1 / 2 ^ 150 ≤ besG 1 (F32.val (absW x)) := by
      rw [besG, pow_one]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left q1 (by linarith only [a0]))
      norm_num at a1 ⊢; linarith only [a1]
    have gp : 0 < besG 1 (F32.val (absW x)) := lt_of_lt_of_le (by positivity) g1
    rw [abs_besG, ← va] at hs
    have e : anyF m fm true T w ws S x =
        rndM m (mul64M m (besYM m fm true w ws S (absW x)) (dirSM m (sgW (wordOf x) (wordOf x &&& 0x7fffffff#32)))) := by
      unfold anyF besYM serM
      dsimp only
      rw [ite_eq_left ((sub_lt hl).2 ⟨not_lt.1 h1, h⟩), ite_eq_left rfl, ite_eq_left rfl, wa]
    obtain ⟨fy, ey⟩ := besY_specM m fm true ok fa (by rw [va, abs_abs]; exact hle) (fun _ => a0.ne')
    rw [Bool.toNat_true, abs_of_pos gp] at ey
    have k := close_sgn m (show Rl _ _ (1 / 2 ^ 27) from ⟨fy, ey⟩) (by positivity) (by norm_num)
      (le_trans (by norm_num) g1) (hs.trans small32) (decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x))
    rw [← sgW_eq, va, i1_sgn hx] at k
    have n0 : i1R (F32.val x) ≠ 0 := abs_pos.1 (by rw [i1R_besG, abs_besG, ← va]; exact gp)
    rw [e]
    refine close_fin k n0 ?_
    rw [i1R_besG, abs_besG, ← va]; exact hs
  · have e : anyF m fm true T w ws S x = ExecFloat.Binary.ofNatBits (coldW true (wordOf x) (wordOf x &&& 0x7fffffff#32)).toNat := by
      unfold anyF
      dsimp only
      rw [ite_eq_right fun c => h ((sub_lt hl).1 c).2, ite_eq_right (by omega)]
    rw [e]; exact coldW_far false fm w ws S h

/-! ## The registrations -/

open Mathri.Registry Mathri.Special.BesselI.F32.Data Mathri.Special.BesselI.F32.P0.Inst

/-- `mathri_i0f_p0_any`, with FMA or without. -/
def i0Fn (fm : Bool) : Fn1 :=
  ⟨"mathri_i0f_p0_any",
    anyIR fm false 0x42b7cd32#32 (i0W.headD 0) (i0W.tail.take 80) i0S⟩

/-- `mathri_i1f_p0_any`, with FMA or without. -/
def i1Fn (fm : Bool) : Fn1 :=
  ⟨"mathri_i1f_p0_any",
    anyIR fm true 0x42b7d002#32 (i1W.headD 0) (i1W.tail.take 79) i1S⟩

theorem i0Fn_spec (fm : Bool) (m : Mode) : I0Spec32 ((i0Fn fm).runM m) 0 :=
  i0_specM m _ fm i0_ok (by decide)

theorem i1Fn_spec (fm : Bool) (m : Mode) : I1Spec32 ((i1Fn fm).runM m) 0 :=
  i1_specM m _ fm i1_ok (by decide)

def i0Cert (fm : Bool) : CertifiedI0f where
  fn := i0Fn fm
  p := 0
  theorem_ := "Mathri.Special.BesselI.F32.P0.Any.i0Cert"
  sound := (funext (i0Fn fm).runM_nearest : (i0Fn fm).runM .nearest = (i0Fn fm).run) ▸
    i0Fn_spec fm .nearest

def i1Cert (fm : Bool) : CertifiedI1f where
  fn := i1Fn fm
  p := 0
  theorem_ := "Mathri.Special.BesselI.F32.P0.Any.i1Cert"
  sound := (funext (i1Fn fm).runM_nearest : (i1Fn fm).runM .nearest = (i1Fn fm).run) ▸
    i1Fn_spec fm .nearest

def i0Alt (fm : Bool) : AnyMode32 where
  F := i0f
  onRun f a := match a with
    | .cr => I0Spec32CR f
    | .p n => I0Spec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofI0f (i0Cert fm)
  anyMode := i0Fn_spec fm
  theorem_ := "Mathri.Special.BesselI.F32.P0.Any.i0Fn_spec"

def i1Alt (fm : Bool) : AnyMode32 where
  F := i1f
  onRun f a := match a with
    | .cr => I1Spec32CR f
    | .p n => I1Spec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofI1f (i1Cert fm)
  anyMode := i1Fn_spec fm
  theorem_ := "Mathri.Special.BesselI.F32.P0.Any.i1Fn_spec"

theorem i0f_alt_any (p : CertifiedI0f) (fm : Bool) (hp : (0 : ℤ) = p.p) (m : Mode) :
    I0Spec32 (p.fn.runAlt (i0Fn fm) m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact i0Fn_spec fm m

theorem i1f_alt_any (p : CertifiedI1f) (fm : Bool) (hp : (0 : ℤ) = p.p) (m : Mode) :
    I1Spec32 (p.fn.runAlt (i1Fn fm) m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact i1Fn_spec fm m

def i0AltFma : AltMode32 where
  F := i0f
  onRun := (i0Alt true).onRun
  promise_iff := (i0Alt true).promise_iff
  impl := ofI0f i0f_p0
  alt := i0Alt true
  anyMode := i0f_alt_any i0f_p0 true rfl
  theorem_ := "Mathri.Special.BesselI.F32.P0.Any.i0f_alt_any"

def i0AltNoFma : AltMode32 where
  F := i0f
  onRun := (i0Alt false).onRun
  promise_iff := (i0Alt false).promise_iff
  impl := ofI0f i0f_p0NoFma
  alt := i0Alt false
  anyMode := i0f_alt_any i0f_p0NoFma false rfl
  theorem_ := "Mathri.Special.BesselI.F32.P0.Any.i0f_alt_any"

def i1AltFma : AltMode32 where
  F := i1f
  onRun := (i1Alt true).onRun
  promise_iff := (i1Alt true).promise_iff
  impl := ofI1f i1f_p0
  alt := i1Alt true
  anyMode := i1f_alt_any i1f_p0 true rfl
  theorem_ := "Mathri.Special.BesselI.F32.P0.Any.i1f_alt_any"

def i1AltNoFma : AltMode32 where
  F := i1f
  onRun := (i1Alt false).onRun
  promise_iff := (i1Alt false).promise_iff
  impl := ofI1f i1f_p0NoFma
  alt := i1Alt false
  anyMode := i1f_alt_any i1f_p0NoFma false rfl
  theorem_ := "Mathri.Special.BesselI.F32.P0.Any.i1f_alt_any"

/-- As `i0AltFma`, for the program of the SPMD versions. -/
def i0AltSpmd : AltMode32 where
  F := i0f
  onRun := (i0Alt true).onRun
  promise_iff := (i0Alt true).promise_iff
  impl := ofI0f i0f_p0Spmd
  alt := i0Alt true
  anyMode := i0f_alt_any i0f_p0Spmd true rfl
  theorem_ := "Mathri.Special.BesselI.F32.P0.Any.i0f_alt_any"

/-- As `i0AltNoFma`, for the program of the SPMD versions. -/
def i0AltSpmdNoFma : AltMode32 where
  F := i0f
  onRun := (i0Alt false).onRun
  promise_iff := (i0Alt false).promise_iff
  impl := ofI0f i0f_p0SpmdNoFma
  alt := i0Alt false
  anyMode := i0f_alt_any i0f_p0SpmdNoFma false rfl
  theorem_ := "Mathri.Special.BesselI.F32.P0.Any.i0f_alt_any"

/-- As `i1AltFma`, for the program of the SPMD versions. -/
def i1AltSpmd : AltMode32 where
  F := i1f
  onRun := (i1Alt true).onRun
  promise_iff := (i1Alt true).promise_iff
  impl := ofI1f i1f_p0Spmd
  alt := i1Alt true
  anyMode := i1f_alt_any i1f_p0Spmd true rfl
  theorem_ := "Mathri.Special.BesselI.F32.P0.Any.i1f_alt_any"

/-- As `i1AltNoFma`, for the program of the SPMD versions. -/
def i1AltSpmdNoFma : AltMode32 where
  F := i1f
  onRun := (i1Alt false).onRun
  promise_iff := (i1Alt false).promise_iff
  impl := ofI1f i1f_p0SpmdNoFma
  alt := i1Alt false
  anyMode := i1f_alt_any i1f_p0SpmdNoFma false rfl
  theorem_ := "Mathri.Special.BesselI.F32.P0.Any.i1f_alt_any"

end Mathri.Special.BesselI.F32.P0.Any
